//! Matched general committed-witness query baseline: one factorized linear
//! projection of the entire execution witness and one shared-C_W opening.
//! It uses the same query sum-check, rather than reproving source execution.
use crate::{committed,projection,Result};
use arecibo::{provider::Bn256EngineZM as E,traits::{evaluation::EvaluationEngineTrait,Engine,TranscriptEngineTrait}};
use ff::{Field,PrimeField};
use halo2curves::bn256::Fr as F;
type TE=<E as Engine>::TE;
fn prefix(ctx:&[u8],rounds:&[[F;3]],point:&[F])->Result<TE> {
    let bytes=bincode::serialize(&(ctx,rounds,point))?;
    let mut tr=TE::new(b"ProofRelay/v11/general-witness-query");
    tr.absorb(b"length",&F::from(bytes.len()as u64));
    let limbs=bytes.chunks(16).map(|b|{let mut r=<F as PrimeField>::Repr::default();r.as_mut()[..b.len()].copy_from_slice(b);Option::<F>::from(F::from_repr(r)).unwrap()}).collect::<Vec<_>>();
    tr.absorb(b"complete-prefix",&limbs.as_slice());Ok(tr)
}
fn eq(t:&[F],s:&[F])->F {t.iter().zip(s).map(|(a,b)|(F::ONE-a)*(F::ONE-b)+a*b).fold(F::ONE,|a,b|a*b)}
fn boolean_point(i:usize,bits:usize)->Vec<F>{(0..bits).map(|k|F::from(((i>>(bits-1-k))&1)as u64)).collect()}
fn kernel_eval(point:&[F],rows:usize,cols:&[usize],rowpoint:&[F],beta:F)->F {
    let rb=rows.trailing_zeros()as usize;let high=point.len()-rb-5;
    let mut out=point[..high].iter().enumerate().map(|(i,x)|if i+1==high{*x}else{F::ONE-x}).fold(F::ONE,|a,b|a*b);
    let mut c=F::ZERO;let mut w=F::ONE;
    for j in cols {c+=w*eq(&boolean_point(*j,5),&point[high..high+5]);w*=beta;}
    out*=c*eq(rowpoint,&point[high+5..]);out
}
pub fn prove(pk:&projection::EvalPK,ctx:&[u8],comm:&committed::Comm,w:&[F],rows:usize,cols:&[usize],rowpoint:&[F],beta:F,claimed:F)->Result<projection::ProjectionProof>{
    if !w.len().is_power_of_two()||64*rows>w.len(){return Err("general query witness shape".into());}
    let mut weights=vec![F::ZERO;w.len()];let mut cw=F::ONE;
    for j in cols {for i in 0..rows {weights[(32+j)*rows+i]=cw*eq(rowpoint,&boolean_point(i,rowpoint.len()));}cw*=beta;}
    let mut values=w.to_vec();let mut claim=claimed;let mut rounds=Vec::new();let mut points=Vec::new();
    let mut tr=prefix(ctx,&[],&[])?;
    while values.len()>1 {
        let half=values.len()/2;let mut c=[F::ZERO;3];
        for i in 0..half {let a=values[half+i]-values[i];let b=weights[half+i]-weights[i];c[0]+=values[i]*weights[i];c[1]+=a*weights[i]+values[i]*b;c[2]+=a*b;}
        if c[0].double()+c[1]+c[2]!=claim {return Err("general query initial/round mismatch".into());}
        rounds.push(c);let t=prefix(ctx,&rounds,&points)?.squeeze(b"general-round")?;
        tr.absorb(b"round-message",&c.as_slice());tr.absorb(b"round-point",&t);
        claim=c[0]+t*(c[1]+t*c[2]);
        for a in [&mut values,&mut weights] {for i in 0..half{let d=a[half+i]-a[i];a[i]+=t*d;}a.truncate(half);}
        points.push(t);
    }
    tr.absorb(b"witness-evaluation",&values[0]);let ck=committed::CK{powers_of_g:Vec::new(),powers_of_h:Vec::new()};
    let opening=<projection::EE as EvaluationEngineTrait<E>>::prove(&ck,pk,&mut tr,comm,w,&points,&values[0])?;
    Ok(projection::ProjectionProof{rounds,eval_w:values[0],opening})
}
pub fn verify(vk:&projection::EvalVK,ctx:&[u8],comm:&committed::Comm,len:usize,rows:usize,cols:&[usize],rowpoint:&[F],beta:F,claimed:F,p:&projection::ProjectionProof)->Result<()> {
    if !len.is_power_of_two()||64*rows>len||p.rounds.len()!=len.trailing_zeros()as usize {return Err("general query proof shape".into());}
    let mut claim=claimed;let mut points=Vec::new();let mut tr=prefix(ctx,&[],&[])?;
    for (i,c)in p.rounds.iter().enumerate(){
        if c[0].double()+c[1]+c[2]!=claim{return Err("general query sumcheck".into());}
        let t=prefix(ctx,&p.rounds[..=i],&points)?.squeeze(b"general-round")?;
        tr.absorb(b"round-message",&c.as_slice());tr.absorb(b"round-point",&t);
        claim=c[0]+t*(c[1]+t*c[2]);points.push(t);
    }
    if claim!=p.eval_w*kernel_eval(&points,rows,cols,rowpoint,beta){return Err("general query terminal".into());}
    tr.absorb(b"witness-evaluation",&p.eval_w);
    <projection::EE as EvaluationEngineTrait<E>>::verify(vk,&mut tr,comm,&points,&p.eval_w,&p.opening)?;Ok(())
}
