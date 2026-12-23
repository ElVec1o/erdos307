// subcrit.rs : independent enumeration for branch h = 173 of the cores M = (39 primes <= 167) u (21 primes >= 179, pool up to POOL)
// with S(M) > 2 - 1e-8.  Fixed point 2^120 in u128 (floors; a sum of 60 terms is within 60 units below the true value; margin 64).
// Prints: number of cores with S > 2 and all primes <= B for B = 400, 800, 1600, 3200, 6400; the cores with S > 2 and max prime > 6400
// (count only, per 59-set); every core with 2 - 1e-8 < S < 2 (the subcritical list) as a GP vector; the number of ambiguous cases.
// Usage: subcrit POOL
const ONE: u128 = 1u128 << 120;
struct St { pool: Vec<u64>, inv: Vec<u128>, pre: Vec<u128>, low: u128, two: u128, cnt: [u64; 5], big: u64, amb: u64, sub: Vec<Vec<u64>>, bigw: Vec<(Vec<u64>, u64)>, ch: Vec<u64> }
fn dfs(st: &mut St, k: usize, i: usize, cur: u128) { let r = 21 - k; let n = st.pool.len();
    if r == 1 { let mut nb = 0u64;
        for j in i..n { let s = cur + st.inv[j]; let p = st.pool[j];
            if s >= st.two + 64 { if p <= 6400 { for (b, bb) in [400u64, 800, 1600, 3200, 6400].iter().enumerate() { if p <= *bb { st.cnt[b] += 1; } } } else { nb += 1; } }
            else if s + 64 > st.two { st.amb += 1; }
            else if s >= st.low + 64 { let mut c = st.ch.clone(); c.push(p); st.sub.push(c); }
            else if s + 64 > st.low { st.amb += 1; }
            else { break; } }
        if nb > 0 { st.big += nb; st.bigw.push((st.ch.clone(), nb)); }
        return; }
    let mut j = i; while j + r <= n { let mx = cur + st.pre[j + r] - st.pre[j]; if mx + 64 < st.low { break; }
        st.ch.push(st.pool[j]); let c2 = cur + st.inv[j]; dfs(st, k + 1, j + 1, c2); st.ch.pop(); j += 1; } }
fn main() { let pmax: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut comp = vec![false; pmax + 1]; let mut pr: Vec<u64> = Vec::new();
    for i in 2..=pmax { if !comp[i] { pr.push(i as u64); let mut j = i * i; while j <= pmax { comp[j] = true; j += i; } } }
    let small: Vec<u64> = pr.iter().cloned().filter(|&p| p <= 167).collect(); assert!(small.len() == 39);
    let pool: Vec<u64> = pr.iter().cloned().filter(|&p| p >= 179).collect();
    let inv: Vec<u128> = pool.iter().map(|&p| ONE / p as u128).collect(); let mut pre = vec![0u128; pool.len() + 1]; for i in 0..pool.len() { pre[i + 1] = pre[i] + inv[i]; }
    let s39: u128 = small.iter().map(|&p| ONE / p as u128).sum();
    let mut st = St { pool, inv, pre, low: 2 * ONE - ONE / 100_000_000, two: 2 * ONE, cnt: [0; 5], big: 0, amb: 0, sub: Vec::new(), bigw: Vec::new(), ch: Vec::new() };
    dfs(&mut st, 0, 0, s39);
    println!("pool to {} : cores with S > 2, all primes <= 400/800/1600/3200/6400 : {:?}", pmax, st.cnt);
    println!("cores with S > 2 and max prime > 6400 : {} ; ambiguous {} ; subcritical (2 - 1e-8 < S < 2) : {}", st.big, st.amb, st.sub.len());
    for (w, nb) in &st.bigw { println!("BIGW tail {:?} : {} cores with u > 6400", &w[w.len() - 4..], nb); }
    for c in &st.sub { let mut v = small.clone(); v.extend(c.iter()); println!("SUB {}", format!("{:?}", v)); } }
