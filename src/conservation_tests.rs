#[cfg(test)]
mod tests{
 use super::*;use ark_relations::r1cs::ConstraintSystem;use crate::relation::{self,RelayCircuit};use ark_relations::r1cs::ConstraintSynthesizer;
 fn fixture()->(serde_json::Value,Vec<Packet>){let root=std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/converted4");(load(root.join("expected.json")).unwrap(),(0..4).map(|i|load(root.join(format!("packets/event-{i}.json"))).unwrap()).collect())}
 fn run(c:RelayCircuit)->bool{let cs=ConstraintSystem::new_ref();c.generate_constraints(cs.clone()).unwrap();cs.is_satisfied().unwrap()}
 #[test]fn bounded_integer_encodings_reject_aliases(){for n in [1,2,4,16,64]{let bound=Fr::from(2u64).pow([n as u64]);for(v,ok)in[(Fr::zero(),true),(bound-Fr::one(),true),(bound,false),(-Fr::one(),false)]{let cs=ConstraintSystem::new_ref();let x=V::new_witness(cs.clone(),||Ok(v)).unwrap();range(&x,n).unwrap();assert_eq!(cs.is_satisfied().unwrap(),ok);}}}
 #[test]fn honest_terminal_drain_and_each_statement_field_is_committed(){
  let(e,ps)=fixture();let c=Challenges{r:Fr::from(7),alpha:Fr::from(11),gamma:Fr::from(13)};let(mut m,_,_)=initial(&e,c).unwrap();m.program=Some(load(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/converted4/params/program.json")).unwrap());let mut z=relation::initial(&e,c).unwrap();
  for p in ps{let(next,advice)=relation::advance(&z,&p,&mut m).unwrap();let circuit=RelayCircuit{advice:advice.clone(),next:next.clone()};assert!(run(circuit.clone()));
   for j in 0..relation::ARITY{let mut bad=circuit.clone();bad.next[j]+=Fr::one();assert!(!run(bad),"output {j}");}
   let mut bad=circuit;bad.advice.ledger.inputs[0].created+=1;assert!(!run(bad));z=next;
  }
  assert!(m.live.is_empty());assert!(z[1].is_zero());assert!(z[3].is_zero());assert_eq!(z[READ_PRODUCT],z[WRITE_PRODUCT]);
 }
 #[test]fn future_reference_fails_even_with_consistent_accumulator(){
  let(e,ps)=fixture();let c=Challenges{r:Fr::from(7),alpha:Fr::from(11),gamma:Fr::from(13)};let(mut m,_,_)=initial(&e,c).unwrap();m.program=Some(load(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/converted4/params/program.json")).unwrap());let z=relation::initial(&e,c).unwrap();let(next,advice)=relation::advance(&z,&ps[0],&mut m).unwrap();
  let mut advice=advice.ledger;advice.inputs[0].created=4;
  let mut output=next;output[READ_PRODUCT]=z[READ_PRODUCT]*fingerprint(&advice.inputs[0].fields().unwrap(),c.alpha,c.gamma);
  let cs=ConstraintSystem::new_ref();let zv=z.iter().map(|v|V::new_witness(cs.clone(),||Ok(*v)).unwrap()).collect::<Vec<_>>();let ov=output.iter().map(|v|V::new_witness(cs.clone(),||Ok(*v)).unwrap()).collect::<Vec<_>>();let pv=ps[0].inputs().unwrap().iter().map(|v|V::new_witness(cs.clone(),||Ok(*v)).unwrap()).collect::<Vec<_>>();constrain(cs.clone(),&zv,&ov,&pv,&advice).unwrap();assert!(!cs.is_satisfied().unwrap());
 }
 #[test]fn runtime_rejects_reconsumption_of_root_token(){let(e,ps)=fixture();let c=Challenges::default();let(mut m,_,_)=initial(&e,c).unwrap();m.program=Some(load(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/converted4/params/program.json")).unwrap());let z=relation::initial(&e,c).unwrap();let(next,_)=relation::advance(&z,&ps[0],&mut m).unwrap();let mut p=ps[0].clone();let mut x=p.inputs().unwrap();x[23]=Fr::from(2);x[24]=next[11];p.public=x.iter().map(encode).collect();assert!(relation::advance(&next,&p,&mut m).is_err());}
}

#[cfg(test)]
mod cached_program_tests {
 use super::*;
 #[test]fn cached_native_program_is_root_bound_and_preserves_transitions(){
  let root=std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/converted4");let e:serde_json::Value=load(root.join("expected.json")).unwrap();
  let c=Challenges{r:Fr::from(7),alpha:Fr::from(11),gamma:Fr::from(13)};let(mut plain,_,_)=initial(&e,c).unwrap();plain.program=Some(load(root.join("params/program.json")).unwrap());let mut cached=plain.clone();let mut z=crate::relation::initial(&e,c).unwrap();
  assert!(cached.cache_program(z[crate::relation::PROGRAM_ROOT]+Fr::one()).is_err());cached.cache_program(z[crate::relation::PROGRAM_ROOT]).unwrap();
  for i in 0..4{let p:Packet=load(root.join(format!("packets/event-{i}.json"))).unwrap();let(a,_)=crate::relation::advance(&z,&p,&mut plain).unwrap();let(b,_)=crate::relation::advance(&z,&p,&mut cached).unwrap();assert_eq!(a,b);z=a;}
 }
}
