// independent MITM: all subsets of W (59 primes) with floor-sum k=sum floor(2^110/p) in [lo,hi]; prints masks. usage: mitm lo hi < primes
use std::io::Read;
fn main(){
 let a: Vec<String> = std::env::args().collect(); let lo: u128 = a[1].parse().unwrap(); let hi: u128 = a[2].parse().unwrap();
 let mut s=String::new(); std::io::stdin().read_to_string(&mut s).unwrap();
 let w: Vec<u128> = s.split_whitespace().map(|x| x.parse().unwrap()).collect(); assert!(w.len()==59);
 let r: Vec<u128> = w.iter().map(|&p| (1u128<<110)/p).collect();
 let gen = |from: usize, to: usize| -> Vec<(u128,u64)> { let mut v: Vec<(u128,u64)> = vec![(0,0)];
   for i in from..to { let n=v.len(); for t in 0..n { let (k,m)=v[t]; v.push((k+r[i], m|(1u64<<i))); } } v.sort_unstable(); v };
 let (n0,n1)=(15usize,37usize);
 let aa = gen(n0,n1); let bb = gen(n1,59); let oo = gen(0,n0);
 eprintln!("lists {} {} {}", oo.len(), aa.len(), bb.len());
 let mut cnt=0u64; let mut pairs=0u64;
 for &(o,om) in &oo { if o>hi {break;} let (l,h)=(lo as i128 - o as i128, hi as i128 - o as i128);
   let (mut jh, mut jl) = (bb.len(), bb.len());
   for &(x,xm) in &aa { let th = h - x as i128; if th<0 {break;} let tl = l - x as i128;
     while jh>0 && (bb[jh-1].0 as i128) > th { jh-=1; }
     while jl>0 && (bb[jl-1].0 as i128) >= tl { jl-=1; }
     for j in jl..jh { println!("HIT {}", om|xm|bb[j].1); cnt+=1; } pairs+=1; } }
 eprintln!("DONE hits {} outer {} pairs {}", cnt, oo.len(), pairs);
}
