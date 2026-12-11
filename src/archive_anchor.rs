//! Recorded public bytes are the composition boundary, not GT annotations.
use crate::{batch,crypto::*,local::{Packet,Policy},Result};
use ark_bn254::{Bn254,Fr,Fq,G1Affine,G2Affine};
use ark_ff::{PrimeField,BigInteger,Zero};
use ark_groth16::{Proof,VerifyingKey};
use serde_json::{json,Value};
use sha2::{Digest,Sha256};
use std::{fs,path::Path};
const V:&str="ProofRelay/v23/full-transcript-record";
fn dec<F:PrimeField>(x:F)->String{x.into_bigint().to_string()}
fn g1(x:G1Affine)->Value{json!([dec(x.x),dec(x.y)])}
fn g2(x:G2Affine)->Value{json!([[dec(x.x.c0),dec(x.x.c1)],[dec(x.y.c0),dec(x.y.c1)]])}
fn limbs(x:Fq)->Vec<Fr>{x.into_bigint().as_ref().iter().map(|x|Fr::from(*x)).collect()}
fn coords(p:&Proof<Bn254>)->Vec<Fr>{[p.a.x,p.a.y,p.b.x.c0,p.b.x.c1,p.b.y.c0,p.b.y.c1,p.c.x,p.c.y].into_iter().flat_map(limbs).collect()}
fn key_limbs(bundle:&Path)->Result<Vec<Fr>>{let d=Sha256::digest(fs::read(bundle.join("params/local.vk"))?);Ok(d.chunks(16).map(Fr::from_le_bytes_mod_order).collect())}
pub fn public(bundle:&Path,bounds:batch::Bounds)->Result<Vec<Fr>>{
 let expected:Value=load(bundle.join("expected.json"))?;let policy:Policy=load(bundle.join("policy.json"))?;let seals=load::<Vec<crate::journal::Seal>>(bundle.join("seals.json"))?;
 Ok(batch::public_inputs(&expected,&policy,&seals,bounds)?.into_iter().take(22).map(crate::nova::fq).collect())
}
fn recorded(bundle:&Path,n:usize,u:&[Fr])->Result<(Fr,Vec<Packet>)>{
 let packets=(0..n).map(|i|load::<Packet>(bundle.join(format!("packets/event-{i}.json")))).collect::<Result<Vec<_>>>()?;
 Ok((packet_root(bundle,&packets,u)?,packets))
}
pub(crate) fn packet_root(bundle:&Path,packets:&[Packet],u:&[Fr])->Result<Fr>{
 let mut initial=vec![Fr::from(0x4152433232u64),Fr::from(packets.len() as u64),hash(u)];initial.extend(key_limbs(bundle)?);let mut r=hash(&initial);
 for (i,p) in packets.iter().enumerate(){let proof:Proof<Bn254>=decode(&p.proof)?;let mut row=vec![Fr::from(0x524f573232u64),r,Fr::from(i as u64)];row.extend(p.inputs()?);row.extend(coords(&proof));r=hash(&row);}Ok(r)
}

// Deterministic challenge over the COMPLETE fixed-capacity message, not its root.
fn transcript_challenge(bundle:&Path,packets:&[Packet],u:&[Fr],b:usize)->Result<Fr>{
 if packets.is_empty()||packets.len()>b||!b.is_power_of_two(){return Err("transcript dimensions".into());}
 let mut input=vec![Fr::from(0x46533233u64),Fr::from(b as u64)];input.extend_from_slice(u);input.extend(key_limbs(bundle)?);
 for i in 0..b{let p=&packets[if i<packets.len(){i}else{0}];let proof:Proof<Bn254>=decode(&p.proof)?;input.push(Fr::from(i as u64));input.extend(p.inputs()?);input.extend(coords(&proof));}
 Ok(hash(&input))
}

pub fn root(bundle:&Path,n:usize,u:&[Fr])->Result<Fr>{Ok(recorded(bundle,n,u)?.0)}
pub fn export(bundle:&Path,n:usize,b:usize,program:usize,out:&Path)->Result<Value>{
 export_profile(bundle,n,b,program,out,false)
}
pub fn export_exact(bundle:&Path,n:usize,b:usize,program:usize,out:&Path)->Result<Value>{
 export_profile(bundle,n,b,program,out,true)
}
fn export_profile(bundle:&Path,n:usize,b:usize,program:usize,out:&Path,exact:bool)->Result<Value>{
 let version=if exact{"ProofRelay/v22/byte-archive-challenge"}else{V};
 let mode=if exact{"independent"}else{"full-transcript"};
 if out.exists(){return Err("export exists".into());}fs::create_dir_all(out)?;
 let bounds=batch::Bounds{events:b,program};let data=batch::load_native(bundle,n,bounds,false)?;let cs=batch::synthesize(&data,bounds,true)?;cs.finalize();let m=cs.to_matrices().ok_or("matrices")?;let a=cs.borrow().ok_or("assignments")?;
 let mat=|x:&Vec<Vec<(Fr,usize)>>|x.iter().map(|row|row.iter().map(|(v,j)|json!([dec(*v),j])).collect::<Vec<_>>()).collect::<Vec<_>>();
 let vk:VerifyingKey<Bn254>=load_bin(bundle.join("params/local.vk"))?;
 let cfg=config();let shape=json!({"version":version,"verifier_mode":mode,"capacity":b,"rows":bounds.rows(),"publics":m.num_instance_variables-1,"witnesses":m.num_witness_variables,"a":mat(&m.a),"b":mat(&m.b),"c":mat(&m.c),"poseidon_ark":cfg.ark.iter().map(|r|r.iter().map(|v|dec(*v)).collect::<Vec<_>>()).collect::<Vec<_>>(),"poseidon_mds":cfg.mds.iter().map(|r|r.iter().map(|v|dec(*v)).collect::<Vec<_>>()).collect::<Vec<_>>(),"local_vk":{"alpha":g1(vk.alpha_g1),"beta":g2(vk.beta_g2),"gamma":g2(vk.gamma_g2),"delta":g2(vk.delta_g2),"k":vk.gamma_abc_g1.iter().map(|p|g1(*p)).collect::<Vec<_>>()},"local_key_limbs":key_limbs(bundle)?.into_iter().map(dec).collect::<Vec<_>>()});
 let u=a.instance_assignment[1..].to_vec();if u!=public(bundle,bounds)?{return Err("public contract mismatch".into());}
 let ps=(0..n).map(|i|->Result<Value>{let p:Packet=load(bundle.join(format!("packets/event-{i}.json")))?;let q:Proof<Bn254>=decode(&p.proof)?;Ok(json!({"a":g1(q.a),"b":g2(q.b),"c":g1(q.c)}))}).collect::<Result<Vec<_>>>()?;
 let (r,packets)=recorded(bundle,n,&u)?;let challenge=if exact{Fr::from(1)}else{transcript_challenge(bundle,&packets,&u,b)?};let assignment=json!({"public":u.iter().map(|x|dec(*x)).collect::<Vec<_>>(),"witness":a.witness_assignment.iter().map(|x|dec(*x)).collect::<Vec<_>>(),"proofs":ps,"events":n,"archive_root":dec(r),"challenge":dec(challenge),"view_root":dec(crate::archive_view::root(bundle,n,b)?)});
 save(out.join("shape.json"),&shape)?;save(out.join("assignment.json"),&assignment)?;save(out.join("public.json"),&json!({"public":u.iter().map(|x|dec(*x)).collect::<Vec<_>>(),"archive_root":dec(r),"challenge":dec(challenge)}))?;
 Ok(json!({"status":"pass","events":n,"constraints":m.num_constraints,"witnesses":m.num_witness_variables,"publics":u.len(),"private_agent_witnesses_read":false,"local_proofs_reissued":false,"root":dec(r)}))
}
// Capture hashes ALL submitted public bytes; it does not verify local proofs.
pub fn capture(bundle:&Path,n:usize,b:usize,issuer:&Path,out:&Path)->Result<Value>{
 capture_profile(bundle,n,b,issuer,out,false)
}
pub fn capture_exact(bundle:&Path,n:usize,b:usize,issuer:&Path,out:&Path)->Result<Value>{
 capture_profile(bundle,n,b,issuer,out,true)
}
fn capture_profile(bundle:&Path,n:usize,b:usize,issuer:&Path,out:&Path,exact:bool)->Result<Value>{
 let version=if exact{"ProofRelay/v22/byte-archive-challenge"}else{V};
 let domain=if exact{0x5345414c3232u64}else{0x5345414c3233u64};
 if !b.is_power_of_two()||n==0||n>b||out.exists(){return Err("capture dimensions or existing record".into());}let u=public(bundle,batch::Bounds{events:b,program:16})?;if n!=u[0].into_bigint().as_ref()[0] as usize{return Err("count".into());}
 let (r,packets)=recorded(bundle,n,&u)?;let challenge=if exact{Fr::from(1)}else{transcript_challenge(bundle,&packets,&u,b)?};{use std::io::Write;let log=out.with_extension("recorded.json");let mut f=fs::OpenOptions::new().write(true).create_new(true).open(&log)?;f.write_all(&serde_json::to_vec(&json!({"version":version,"public":u.iter().map(|x|dec(*x)).collect::<Vec<_>>(),"packets":packets}))?)?;f.sync_all()?;fs::File::open(log.parent().ok_or("log parent")?)?.sync_all()?;}let mut m=vec![Fr::from(domain),r,hash(&u),Fr::from(n as u64),Fr::from(b as u64),challenge];m.extend(key_limbs(bundle)?);
 let sk=load_bin(issuer.join("issuer-only/authority.secret"))?;let policy:Policy=load(bundle.join("policy.json"))?;
 use ark_ec::{Group,CurveGroup};if encode(&(ark_ed_on_bn254::EdwardsProjective::generator()*sk).into_affine())!=policy.authority{return Err("capture authority key".into());}
 let seal=json!({"version":version,"events":n,"capacity":b,"challenge":dec(challenge),"archive_root":dec(r),"context_digest":dec(hash(&u)),"local_key_limbs":key_limbs(bundle)?.into_iter().map(dec).collect::<Vec<_>>(),"signature":sign(sk,hash(&m)),"local_proofs_verified":false});save(out,&seal)?;Ok(json!({"status":"pass","recorded_public_archive":true,"local_proofs_verified":false,"capture_authorizes_execution":false}))
}
pub fn verify_capture(bundle:&Path,n:usize,b:usize,seal:&Path,out:&Path)->Result<Value>{
 verify_capture_profile(bundle,n,b,seal,out,false)
}
fn verify_capture_profile(bundle:&Path,n:usize,b:usize,seal:&Path,out:&Path,exact:bool)->Result<Value>{
 let record_version=if exact{"ProofRelay/v22/byte-archive-challenge"}else{V};
 let domain=if exact{0x5345414c3232u64}else{0x5345414c3233u64};
 let z:Value=load(seal)?;if z["version"]!=record_version||z["events"].as_u64()!=Some(n as u64)||z["capacity"].as_u64()!=Some(b as u64){return Err("capture context".into());}
 let u=public(bundle,batch::Bounds{events:b,program:16})?;if u[0]!=Fr::from(n as u64){return Err("approved count".into());}let r:Fr=z["archive_root"].as_str().ok_or("root")?.parse().map_err(|_|"root field")?;
 if dec(r)!=z["archive_root"].as_str().ok_or("canonical root")?{return Err("noncanonical archive root".into());}
 if dec(hash(&u))!=z["context_digest"].as_str().ok_or("context")?||z["local_key_limbs"]!=json!(key_limbs(bundle)?.into_iter().map(dec).collect::<Vec<_>>()){return Err("capture context/key".into());}
 let challenge:Fr=z["challenge"].as_str().ok_or("challenge")?.parse().map_err(|_|"challenge field")?;if dec(challenge)!=z["challenge"].as_str().unwrap(){return Err("noncanonical challenge".into());}
 if exact&&challenge.is_zero(){return Err("exact compatibility challenge is zero".into());}
 let mut m=vec![Fr::from(domain),r,hash(&u),Fr::from(n as u64),Fr::from(b as u64),challenge];m.extend(key_limbs(bundle)?);let policy:Policy=load(bundle.join("policy.json"))?;let sig:Signature=serde_json::from_value(z["signature"].clone())?;
 if !crate::journal::signature_valid(decode(&policy.authority)?,hash(&m),&sig)?{return Err("archive signature".into());}
 save(out,&json!({"public":u.iter().map(|x|dec(*x)).collect::<Vec<_>>(),"archive_root":dec(r),"challenge":dec(challenge)}))?;
 Ok(json!({"status":"pass","capture_authorizes_execution":false,"recorded_root":dec(r)}))
}

pub fn verify(bundle:&Path,n:usize,b:usize,seal:&Path,keys:&Path,proof:&Path,executable:&Path)->Result<Value>{
 verify_profile(bundle,n,b,seal,keys,proof,executable,false)
}
pub fn verify_exact(bundle:&Path,n:usize,b:usize,seal:&Path,keys:&Path,proof:&Path,executable:&Path)->Result<Value>{
 verify_profile(bundle,n,b,seal,keys,proof,executable,true)
}
fn verify_profile(bundle:&Path,n:usize,b:usize,seal:&Path,keys:&Path,proof:&Path,executable:&Path,exact:bool)->Result<Value>{
 let version=if exact{"ProofRelay/v22/full-source-verifier"}else{"ProofRelay/v23/full-transcript-verifier"};
 let mode=if exact{"independent"}else{"full-transcript"};
 let t=std::time::Instant::now();let m:Value=load(keys.join("manifest.json"))?;
 if m["version"]!=version||m["local_verifier_mode"]!=mode||m["canonical_view"]!=true||m["capacity"].as_u64()!=Some(b as u64)||m["local_key_limbs"]!=json!(key_limbs(bundle)?.into_iter().map(dec).collect::<Vec<_>>()){return Err("approved outer profile/local key".into());}
 let tmp=std::env::temp_dir().join(format!("proofrelay-public-{}.json",encode(&crate::json_adapter::salt())));
 verify_capture_profile(bundle,n,b,seal,&tmp,exact)?;
 let view=if m["canonical_view"]==true {let side:Value=load(proof.with_extension("view.json"))?;let value=side["view_root"].as_str().ok_or("view output")?;let v:Fr=value.parse().map_err(|_|"view output field")?;if dec(v)!=value{return Err("noncanonical view output".into());}let mut pubdata:Value=load(&tmp)?;pubdata["view_root"]=json!(value);save(&tmp,&pubdata)?;json!(value)}else{Value::Null};
 let sig_ms=t.elapsed().as_secs_f64()*1000.;
 let p=std::process::Command::new(executable).args(["verify"]).arg(keys).arg(&tmp).arg(proof).output();let _=fs::remove_file(&tmp);let p=p?;
 if !p.status.success(){return Err(format!("outer verification failed: {}",String::from_utf8_lossy(&p.stderr)).into());}
 let text=String::from_utf8(p.stdout)?;let z:Value=serde_json::from_str(text.lines().last().ok_or("outer result")?)?;
 if z["status"]!="pass"{return Err("outer verifier result".into());}
 Ok(json!({"status":"pass","private_computation_authorized":true,"source_execution_certified":true,"three_group_query_annotations_required":false,"recorder_randomness_trusted":false,"full_transcript_fiat_shamir":!exact,"verification_profile":mode,"batching_hash_assumption_required":!exact,"capture_verify_ms":sig_ms,"total_verify_ms":t.elapsed().as_secs_f64()*1000.,"certified_view_root":view,"outer":z,"total_certificate_bytes":fs::metadata(proof)?.len()+fs::metadata(seal)?.len()+if m["canonical_view"]==true{fs::metadata(proof.with_extension("view.json"))?.len()}else{0},"source_or_packet_archive_read":false,"agent_private_witnesses_read":false}))
}
// Public-group cancellation used only as a necessity control. It preserves the
// weighted native equation after r while changing original native proofs.
pub fn forge_after_challenge(bundle:&Path,n:usize,b:usize,challenge:&str,out:&Path)->Result<Value>{
 if n<3||out.exists(){return Err("forge control dimensions".into());}let r:Fr=challenge.parse().map_err(|_|"challenge")?;
 use ark_ff::Field;use ark_ec::{Group,CurveGroup};
 std::fs::create_dir_all(out.join("packets"))?;
 for p in std::fs::read_dir(bundle)?{let p=p?;if p.file_type()?.is_file(){std::fs::copy(p.path(),out.join(p.file_name()))?;}}
 std::fs::create_dir(out.join("params"))?;for p in std::fs::read_dir(bundle.join("params"))?{let p=p?;if p.file_type()?.is_file(){std::fs::copy(p.path(),out.join("params").join(p.file_name()))?;}}
 for i in 0..n{let mut p:Packet=load(bundle.join(format!("packets/event-{i}.json")))?;let mut q:Proof<Bn254>=decode(&p.proof)?;
 if i==1{q.c=(q.c+ark_bn254::G1Projective::generator()).into_affine();}if i==2{q.c=(q.c+(-ark_bn254::G1Projective::generator()*r.inverse().ok_or("zero r")?)).into_affine();}p.proof=encode(&q);save(out.join(format!("packets/event-{i}.json")),&p)?;}
 let vk:VerifyingKey<Bn254>=load_bin(bundle.join("params/local.vk"))?;let mut individually_valid=0;let mut pairs_a=Vec::new();let mut pairs_b=Vec::new();let mut csum=ark_bn254::G1Projective::default();let mut sums=vec![Fr::zero();26];let(mut w,mut total)=(Fr::from(1),Fr::zero());
 for i in 0..b{let p:Packet=load(out.join(format!("packets/event-{}.json",if i<n{i}else{0})))?;let q:Proof<Bn254>=decode(&p.proof)?;let x=p.inputs()?;if i<n&&crate::local::valid(&vk,&p)?{individually_valid+=1;}
 pairs_a.push((q.a*w).into_affine());pairs_b.push(q.b);csum+=q.c*w;for j in 0..26{sums[j]+=x[j]*w;}total+=w;w*=r;}
 let mut input=vk.gamma_abc_g1[0]*total;for j in 0..26{input+=vk.gamma_abc_g1[j+1]*sums[j];}
 pairs_a.extend([csum.into_affine(),input.into_affine(),(-vk.alpha_g1*total).into_affine()]);pairs_b.extend([-vk.delta_g2,-vk.gamma_g2,vk.beta_g2]);
 use ark_ec::pairing::Pairing;let accepted=Bn254::multi_pairing(pairs_a,pairs_b).is_zero();if !accepted||individually_valid!=n-2{return Err("cancellation control failed".into());}
 Ok(json!({"status":"pass","invalid_original_proofs":2,"individually_valid_proofs":individually_valid,"unbound_native_batch_accepts":accepted,"requires_archive_change_after_challenge":true,"private_witnesses_used":false}))
}

// Strong-trust comparison: the service actually replays source and local proofs
// before signing an execution verdict. This key's role is NOT a byte recorder.
pub fn trusted_replay_issue(bundle:&Path,n:usize,b:usize,issuer:&Path,out:&Path)->Result<Value>{
 let t=std::time::Instant::now();let checked=native_complete(bundle,n,b)?;
 let u=public(bundle,batch::Bounds{events:b,program:16})?;let v:Fr=checked["certified_view_root"].as_str().unwrap().parse().map_err(|_|"native view")?;let a:Fr=checked["archive_root"].as_str().unwrap().parse().map_err(|_|"native root")?;
 let mut m=vec![Fr::from(0x5452533232u64),hash(&u),a,v,Fr::from(n as u64),Fr::from(b as u64)];m.extend(key_limbs(bundle)?);
 let sk=load_bin(issuer.join("issuer-only/authority.secret"))?;let policy:Policy=load(bundle.join("policy.json"))?;
 use ark_ec::{Group,CurveGroup};if encode(&(ark_ed_on_bn254::EdwardsProjective::generator()*sk).into_affine())!=policy.authority{return Err("service key".into());}
 save(out,&json!({"version":"ProofRelay/v22/trusted-replay","events":n,"capacity":b,"context_digest":dec(hash(&u)),"archive_root":dec(a),"view_root":dec(v),"local_key_limbs":key_limbs(bundle)?.into_iter().map(dec).collect::<Vec<_>>(),"signature":sign(sk,hash(&m))}))?;
 Ok(json!({"status":"pass","service_ms":t.elapsed().as_secs_f64()*1000.,"replay":checked,"certificate_bytes":fs::metadata(out)?.len(),"trusted_source_and_local_verifier":true}))
}
pub fn trusted_replay_verify(bundle:&Path,n:usize,b:usize,verdict:&Path)->Result<Value>{
 let t=std::time::Instant::now();let z:Value=load(verdict)?;if z["version"]!="ProofRelay/v22/trusted-replay"||z["events"].as_u64()!=Some(n as u64)||z["capacity"].as_u64()!=Some(b as u64){return Err("trusted service context".into());}
 let u=public(bundle,batch::Bounds{events:b,program:16})?;if u[0]!=Fr::from(n as u64)||z["context_digest"]!=dec(hash(&u))||z["local_key_limbs"]!=json!(key_limbs(bundle)?.into_iter().map(dec).collect::<Vec<_>>()){return Err("trusted service context/key".into());}
 let parse=|name:&str|->Result<Fr>{let s=z[name].as_str().ok_or("service field")?;let x:Fr=s.parse().map_err(|_|"service field")?;if dec(x)!=s{return Err("noncanonical service field".into());}Ok(x)};
 let a=parse("archive_root")?;let v=parse("view_root")?;let mut m=vec![Fr::from(0x5452533232u64),hash(&u),a,v,Fr::from(n as u64),Fr::from(b as u64)];m.extend(key_limbs(bundle)?);
 let policy:Policy=load(bundle.join("policy.json"))?;let sig:Signature=serde_json::from_value(z["signature"].clone())?;
 if !crate::journal::signature_valid(decode(&policy.authority)?,hash(&m),&sig)?{return Err("trusted service signature".into());}
 Ok(json!({"status":"pass","total_verify_ms":t.elapsed().as_secs_f64()*1000.,"trusted_source_and_local_verifier":true,"source_execution_certified":true,"certified_view_root":dec(v),"certificate_bytes":fs::metadata(verdict)?.len()}))
}

pub fn native_complete(bundle:&Path,n:usize,b:usize)->Result<Value>{
 let t=std::time::Instant::now();let packets=std::cell::RefCell::new(Vec::new());let mut z=crate::client::replay_with_capture(bundle,n,true,Some(&bundle.join(format!("compact-{n}.bin"))),None,Some(&packets))?;
 let packets=packets.into_inner();let u=public(bundle,batch::Bounds{events:b,program:16})?;let a=packet_root(bundle,&packets,&u)?;let rows=crate::archive_view::rows_packets(&packets,b)?;let v=crate::archive_view::tree(&rows).last().unwrap()[0];
 z["archive_root"]=json!(dec(a));z["certified_view_root"]=json!(dec(v));z["total_verify_ms"]=json!(t.elapsed().as_secs_f64()*1000.);z["source_execution_certified"]=json!(true);z["certificate_bytes"]=json!(fs::metadata(bundle.join(format!("compact-{n}.bin")))?.len());Ok(z)
}
