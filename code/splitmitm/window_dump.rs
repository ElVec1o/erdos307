use std::io::BufRead;
fn main(){ let sc=4611686018427387904.0f64; let tau=2f64.powi(-40);
 for line in std::io::stdin().lock().lines(){ let line=line.unwrap(); let v:Vec<i64>=line.split_whitespace().map(|x|x.parse().unwrap()).collect(); let s:Vec<u64>=v[4..].iter().map(|&x|x as u64).collect();
  let r:Vec<u64>=s.iter().map(|&p|(1u64<<62)/p).collect();
  // split_mitm::bounds
  let n=r.len(); let sig=r.iter().sum::<u64>() as f64/sc; let dt=sig*sig-4.0*(1.0-tau); let xl=(sig-dt.sqrt())/2.0; let d0=sig*sig-4.0; let xh=if d0>0.0{(sig-d0.sqrt())/2.0}else{sig/2.0};
  let sens=sig/dt.sqrt().max(1e-9); let m=(1u64<<16)+(n as f64*(2.0+sens)) as u64+n as u64+((xh*sc)*1e-14) as u64;
  let lo1=((xl*sc) as u64).saturating_sub(m); let hi1=(xh*sc) as u64+m;
  // stageA2
  let s2:f64=s.iter().map(|&p|1.0/p as f64).sum(); let xm0=(s2-(s2*s2-4.0).sqrt())/2.0; let xmt=(s2-(s2*s2-4.0*(1.0-tau)).sqrt())/2.0;
  let lo2=(((xmt-1e-12)*sc).floor() as u64).saturating_sub(64); let hi2=((xm0+1e-12)*sc).ceil() as u64;
  let ps:Vec<String>=s.iter().map(|x|x.to_string()).collect();
  println!("[{},{},{},{},{},[{}]]",v[0],lo1,hi1,lo2,hi2,ps.join(",")); }
}
