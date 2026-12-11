//! A conventional authenticated range index, built after full native validation.
//! This baseline authenticates all selected bytes, not merely a claimed count.
use crate::{crypto::*,nova,receipt_query::Request,Result};
use serde::{Serialize,Deserialize};
use bincode::Options;
use sha2::{Digest,Sha256};
use std::{collections::BTreeSet,fs,path::Path,time::Instant};
const V:&str="ProofRelay/v13/canonical-receipt-audit";
#[derive(Serialize,Deserialize)]#[serde(deny_unknown_fields)]
struct Handle{version:String,root:String,rows:usize,events:usize,lanes:[usize;2]}
#[derive(Serialize,Deserialize)]
struct Index{rows:Vec<u8>,tree:Vec<String>,handle:Handle}
#[derive(Clone,Serialize,Deserialize)]#[serde(deny_unknown_fields)]
struct Proof{version:String,root:String,lo:usize,hi:usize,bytes:Vec<u8>,siblings:Vec<String>}
fn sha(b:&[u8])->String{hex::encode(Sha256::digest(b))}
fn leaf(i:usize,b:u8)->String{sha(&[b"ProofRelay/v13/merkle-leaf".as_slice(),&(i as u64).to_le_bytes(),&[b]].concat())}
fn node(a:&str,b:&str)->Result<String>{Ok(sha(&[b"ProofRelay/v13/merkle-node".as_slice(),&hex::decode(a)?,&hex::decode(b)?].concat()))}
fn read_proof(path:&Path)->Result<Proof>{let b=crate::wire::read_bounded(path,8*1024*1024)?;Ok(bincode::DefaultOptions::new().with_fixint_encoding().with_limit(8*1024*1024).reject_trailing_bytes().deserialize(&b)?)}
fn query(q:&Request,h:&Handle)->Result<(usize,usize)>{
 if q.version!=V||q.channel!="receipt_address"||q.lane>1||q.start<1||q.start>=q.end||q.end>h.lanes[q.lane]+1||q.predicates.len()>3{return Err("Merkle range scope".into());}let mut seen=BTreeSet::new();
 for p in &q.predicates{let n=match p.field{0|7=>3,3=>16,_=>return Err("Merkle predicate field".into())};if p.equals as usize>=n||!seen.insert(p.field){return Err("Merkle predicate domain".into());}}
 let off=if q.lane==0{0}else{h.lanes[0]};Ok((off+q.start-1,off+q.end-1))
}
pub fn build(bundle:&Path,n:usize,keys:&Path,native:&Path,out:&Path)->Result<serde_json::Value>{
 if out.exists(){return Err("Merkle index exists".into());}let start=Instant::now();fs::create_dir(out)?;
 // Build only from values captured DURING native verification. Re-reading
 // separate packet files afterwards would authenticate an unverified dataset.
 let cache=out.join("verified-native.bin");let validation=crate::native_certificate::verified_query_cache(bundle,n,keys,native,&cache)?;let construct=Instant::now();let captured:Vec<u8>=nova::bin_load(&cache)?;fs::remove_file(cache)?;if captured.len()!=n{return Err("Merkle verified row count".into());}
 let mut lanes=[0usize;2];for x in &captured{lanes[usize::from(x&3==2)]+=1;}
 let size=n.max(2).next_power_of_two();let mut bytes=vec![0u8;size];let mut seen=[0usize;2];
 for x in captured{let lane=usize::from(x&3==2);let at=if lane==0{seen[0]}else{lanes[0]+seen[1]};seen[lane]+=1;bytes[at]=x;}
 let mut tree=vec![String::new();2*size];for i in 0..size{tree[size+i]=leaf(i,bytes[i]);}for i in(1..size).rev(){tree[i]=node(&tree[2*i],&tree[2*i+1])?;}
 let h=Handle{version:V.into(),root:tree[1].clone(),rows:size,events:n,lanes};save(out.join("approved-root.json"),&h)?;let index=Index{rows:bytes,tree,handle:h};nova::bin_save(out.join("index.bin"),&index)?;
 Ok(serde_json::json!({"status":"pass","bootstrap_ms":start.elapsed().as_secs_f64()*1000.,"construction_ms":construct.elapsed().as_secs_f64()*1000.,"native_validation":validation,"index_bytes":fs::metadata(out.join("index.bin"))?.len(),"handle_bytes":fs::metadata(out.join("approved-root.json"))?.len(),"full_archive_read_at_bootstrap":true,"public_source_table_read":true}))
}
fn collect(idx:&Index,at:usize,l:usize,r:usize,lo:usize,hi:usize,out:&mut Vec<String>){if r<=lo||l>=hi{out.push(idx.tree[at].clone());return;}if r-l==1{return;}let m=(l+r)/2;collect(idx,at*2,l,m,lo,hi,out);collect(idx,at*2+1,m,r,lo,hi,out);}
pub fn prove(index:&Path,request:&Path,out:&Path)->Result<serde_json::Value>{if out.exists(){return Err("Merkle proof exists".into());}let start=Instant::now();let idx:Index=nova::bin_load(index.join("index.bin"))?;let q:Request=load(request)?;let(lo,hi)=query(&q,&idx.handle)?;let mut siblings=Vec::new();collect(&idx,1,0,idx.handle.rows,lo,hi,&mut siblings);let proof=Proof{version:V.into(),root:idx.handle.root,lo,hi,bytes:idx.rows[lo..hi].to_vec(),siblings};nova::bin_save(out,&proof)?;Ok(serde_json::json!({"status":"pass","query_prove_ms":start.elapsed().as_secs_f64()*1000.,"proof_bytes":fs::metadata(out)?.len(),"revealed_rows":hi-lo}))}
fn recover(h:&Handle,p:&Proof,l:usize,r:usize,bi:&mut usize,si:&mut usize)->Result<String>{if r<=p.lo||l>=p.hi{let v=p.siblings.get(*si).ok_or("Merkle missing sibling")?;*si+=1;let b=hex::decode(v)?;if b.len()!=32{return Err("Merkle digest size".into());}return Ok(v.clone());}if r-l==1{let b=*p.bytes.get(*bi).ok_or("Merkle missing row")?;*bi+=1;return Ok(leaf(l,b));}let m=(l+r)/2;node(&recover(h,p,l,m,bi,si)?,&recover(h,p,m,r,bi,si)?)}
fn verify(h:&Handle,q:&Request,p:&Proof)->Result<u64>{let(lo,hi)=query(q,h)?;if h.version!=V||h.events!=h.lanes.iter().sum::<usize>()||h.rows!=h.events.max(2).next_power_of_two()||p.version!=V||p.root!=h.root||p.lo!=lo||p.hi!=hi||p.bytes.len()!=hi-lo{return Err("Merkle statement".into());}let(mut bi,mut si)=(0,0);let root=recover(h,p,0,h.rows,&mut bi,&mut si)?;if root!=h.root||bi!=p.bytes.len()||si!=p.siblings.len(){return Err("Merkle range proof".into());}
 Ok(p.bytes.iter().filter(|x|q.predicates.iter().all(|p|match p.field{0=>**x&3,3=>(**x>>2)&15,7=>(**x>>6)&3,_=>unreachable!()}==p.equals)).count()as u64)
}
pub fn verify_file(handle:&Path,request:&Path,proof:&Path)->Result<serde_json::Value>{let start=Instant::now();let h:Handle=load(handle)?;let q:Request=load(request)?;let p:Proof=read_proof(proof)?;let count=verify(&h,&q,&p)?;Ok(serde_json::json!({"status":"pass","count":count,"query_verify_ms":start.elapsed().as_secs_f64()*1000.,"retained_rows":0,"owned_root_required":true}))}
pub fn attacks(handle:&Path,request:&Path,proof:&Path)->Result<serde_json::Value>{let h:Handle=load(handle)?;let q:Request=load(request)?;let p:Proof=read_proof(proof)?;verify(&h,&q,&p)?;let mut rejected=0;for k in 0..4{let mut b=p.clone();match k{0=>b.bytes[0]^=1,1=>b.lo+=1,2=>b.root="00".repeat(32),_=>b.siblings.push("00".repeat(32))};if verify(&h,&q,&b).is_ok(){return Err("Merkle mutation accepted".into());}rejected+=1;}Ok(serde_json::json!({"status":"pass","rejected":rejected}))}

#[cfg(test)]mod tests{use super::*;
 #[test]fn every_nonempty_range_is_position_bound_and_rejects_extra_siblings(){for d in 1..=5{let n=1usize<<d;let bytes=(0..n).map(|i|(i%3)as u8|(((i%16)as u8)<<2)).collect::<Vec<_>>();let mut tree=vec![String::new();2*n];for i in 0..n{tree[n+i]=leaf(i,bytes[i]);}for i in(1..n).rev(){tree[i]=node(&tree[2*i],&tree[2*i+1]).unwrap();}let h=Handle{version:V.into(),root:tree[1].clone(),rows:n,events:n,lanes:[n,0]};let idx=Index{rows:bytes,tree,handle:h};for lo in 0..n{for hi in lo+1..=n{let mut siblings=Vec::new();collect(&idx,1,0,n,lo,hi,&mut siblings);let mut p=Proof{version:V.into(),root:idx.handle.root.clone(),lo,hi,bytes:idx.rows[lo..hi].to_vec(),siblings};let q=Request{version:V.into(),channel:"receipt_address".into(),lane:0,start:lo+1,end:hi+1,predicates:Vec::new()};assert_eq!(verify(&idx.handle,&q,&p).unwrap(),(hi-lo)as u64);p.siblings.push("00".repeat(32));assert!(verify(&idx.handle,&q,&p).is_err());}}}}
}
