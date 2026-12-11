//! Canonical public receipt view certified by the complete execution circuit.
use crate::{crypto::*,local::Packet,Result};
use ark_bn254::Fr;use ark_ff::{PrimeField,BigInteger,Zero};use serde_json::{json,Value};use std::path::Path;
const LEAF:u64=0x564c463232;const NODE:u64=0x564e443232;
fn num(x:Fr)->usize{x.into_bigint().as_ref()[0] as usize}
pub fn rows(bundle:&Path,n:usize,b:usize)->Result<Vec<[Fr;3]>>{
 let packets=(0..n).map(|i|load::<Packet>(bundle.join(format!("packets/event-{i}.json")))).collect::<Result<Vec<_>>>()?;rows_packets(&packets,b)
}
pub fn rows_packets(packets:&[Packet],b:usize)->Result<Vec<[Fr;3]>>{
 if !b.is_power_of_two()||packets.is_empty()||packets.len()>b{return Err("view dimensions".into());}let mut rows=Vec::new();for p in packets{let x=p.inputs()?;let lane=usize::from(x[0]==Fr::from(2));rows.push((lane,num(x[23]),[x[0],x[3],x[7]]));}
 rows.sort_by_key(|(l,s,_)|(*l,*s));let mut y=rows.into_iter().map(|(_,_,x)|x).collect::<Vec<_>>();y.resize(b,[Fr::zero();3]);Ok(y)
}
pub fn tree(y:&[[Fr;3]])->Vec<Vec<Fr>>{
 let mut t=vec![y.iter().enumerate().map(|(i,x)|hash(&[Fr::from(LEAF),Fr::from(i as u64),x[0],x[1],x[2]])).collect::<Vec<_>>()];let mut level=0;
 while t.last().unwrap().len()>1{let row=t.last().unwrap().chunks(2).map(|x|hash(&[Fr::from(NODE),Fr::from(level),x[0],x[1]])).collect();t.push(row);level+=1;}t
}
pub fn root(bundle:&Path,n:usize,b:usize)->Result<Fr>{if !b.is_power_of_two()||n>b{return Err("view capacity".into());}Ok(tree(&rows(bundle,n,b)?).last().unwrap()[0])}
fn emit(t:&[Vec<Fr>],level:usize,index:usize,lo:usize,hi:usize,siblings:&mut Vec<String>){let start=index<<level;let end=start+(1<<level);if end<=lo||start>=hi{siblings.push(encode(&t[level][index]));}else if level>0{emit(t,level-1,index*2,lo,hi,siblings);emit(t,level-1,index*2+1,lo,hi,siblings);}}
pub fn prove(bundle:&Path,n:usize,b:usize,lo:usize,hi:usize,out:&Path)->Result<Value>{if lo>=hi||hi>n{return Err("view interval".into());}let y=rows(bundle,n,b)?;let t=tree(&y);let mut siblings=vec![];emit(&t,t.len()-1,0,lo,hi,&mut siblings);let z=json!({"version":"ProofRelay/v22/canonical-range","start":lo,"end":hi,"rows":y[lo..hi].iter().map(|r|r.map(|x|encode(&x))).collect::<Vec<_>>(),"siblings":siblings});save(out,&z)?;Ok(json!({"status":"pass","proof_bytes":std::fs::metadata(out)?.len(),"root":encode(t.last().unwrap().first().unwrap())}))}
pub fn verify(root:&str,b:usize,n:usize,lo:usize,hi:usize,proof:&Path,field:usize,value:u64)->Result<Value>{
 if !b.is_power_of_two()||n>b||lo>=hi||hi>n||field>2||value>if field==1{15}else{2}{return Err("query context".into());}
 let z:Value=load(proof)?;if z["version"]!="ProofRelay/v22/canonical-range"||z["start"].as_u64()!=Some(lo as u64)||z["end"].as_u64()!=Some(hi as u64){return Err("query binding".into());}
 let y=serde_json::from_value::<Vec<[String;3]>>(z["rows"].clone())?.into_iter().map(|r|Ok([decode::<Fr>(&r[0])?,decode::<Fr>(&r[1])?,decode::<Fr>(&r[2])?])).collect::<Result<Vec<_>>>()?;
 let ss:Vec<String>=serde_json::from_value(z["siblings"].clone())?;if y.len()!=hi-lo||ss.len()>2*b{return Err("range framing".into());}let mut idx=0;
 fn walk(l:usize,i:usize,lo:usize,hi:usize,y:&[[Fr;3]],s:&[String],at:&mut usize)->Result<Fr>{let a=i<<l;let e=a+(1<<l);if e<=lo||a>=hi{let p=s.get(*at).ok_or("missing sibling")?;*at+=1;decode(p)}else if l==0{let r=y[a-lo];Ok(hash(&[Fr::from(LEAF),Fr::from(a as u64),r[0],r[1],r[2]]))}else{Ok(hash(&[Fr::from(NODE),Fr::from((l-1) as u64),walk(l-1,i*2,lo,hi,y,s,at)?,walk(l-1,i*2+1,lo,hi,y,s,at)?]))}}
 let r=walk(b.trailing_zeros() as usize,0,lo,hi,&y,&ss,&mut idx)?;let approved:Fr=root.parse().map_err(|_|"approved decimal view root")?;if r!=approved||idx!=ss.len(){return Err("approved view root".into());}let count=y.iter().filter(|r|r[field]==Fr::from(value)).count();Ok(json!({"status":"pass","count":count,"execution_authority_created":false}))
}
