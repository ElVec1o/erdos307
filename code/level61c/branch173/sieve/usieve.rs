// usieve.rs: branch h=173, families W2, W3.  For each prime u (u = 3 mod 4, u >= 179, not in W, u <= T) decide whether the one-tail core
// W u {u} is killed by a prime witness w <= T:  w | c = u*A + D with c = F(core)+-2M  (A = F(W)+-2D(W), D = prod W), and (M|w) = -1, M = D*u.
// Then y*c + M is a non-square for every y.  Class u = -D/A mod w; (M|w) = (-A|w).  Usage: usieve T  (writes surv_W2.txt, surv_W3.txt)
use std::io::Write;
fn jac(mut a: u64, mut n: u64) -> i32 { // Jacobi symbol (a|n), n odd > 0
    a %= n; let mut r = 1;
    while a != 0 { while a % 2 == 0 { a /= 2; let m = n % 8; if m == 3 || m == 5 { r = -r; } }
        std::mem::swap(&mut a, &mut n); if a % 4 == 3 && n % 4 == 3 { r = -r; } a %= n; }
    if n == 1 { r } else { 0 } }
fn inv(a: u64, m: u64) -> u64 { let (mut t, mut nt, mut r, mut nr) = (0i64, 1i64, m as i64, a as i64);
    while nr != 0 { let q = r / nr; let x = t - q * nt; t = nt; nt = x; let y = r - q * nr; r = nr; nr = y; }
    if t < 0 { t += m as i64; } t as u64 }
fn main() {
    let t: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    // prime bitset (odd only index i -> 2i+1)
    let mut comp = vec![0u8; t / 16 + 2]; // bit i for odd number 2i+1
    let isc = |c: &Vec<u8>, i: usize| (c[i >> 3] >> (i & 7)) & 1 == 1;
    let mut i = 1; while (2 * i + 1) * (2 * i + 1) <= t { if !isc(&comp, i) { let p = 2 * i + 1; let mut j = (p * p - 1) / 2; while 2 * j + 1 <= t { comp[j >> 3] |= 1 << (j & 7); j += p; } } i += 1; }
    let isprime = |n: usize| n == 2 || (n % 2 == 1 && n >= 3 && n <= t && !isc(&comp, (n - 1) / 2));
    let small: Vec<u64> = (2..173u64).filter(|&n| (2..n).all(|d| n % d != 0)).collect(); assert!(small.len() == 39);
    let w1: Vec<u64> = (179..=281u64).filter(|&n| (2..n).all(|d| n % d != 0)).collect(); assert!(w1.len() == 20);
    let w2t: Vec<u64> = w1.iter().map(|&p| if p == 281 { 283 } else { p }).collect();
    let w3t: Vec<u64> = w1.iter().map(|&p| if p == 277 { 283 } else { p }).collect();
    for (name, tail) in [("W2", w2t), ("W3", w3t)] {
        let mut ws = small.clone(); ws.extend(tail.iter()); assert!(ws.len() == 59);
        let mut killed = vec![0u8; t / 8 + 2];
        let mut pre = vec![1u64; 60]; let mut suf = vec![1u64; 60];
        let mut nw = 0u64; let mut w = 3usize;
        while w <= t { if isprime(w) && !ws.contains(&(w as u64)) {
            let wm = w as u64; nw += 1;
            for k in 0..59 { pre[k + 1] = pre[k] * (ws[k] % wm) % wm; } suf[59] = 1; for k in (0..59).rev() { suf[k] = suf[k + 1] * (ws[k] % wm) % wm; }
            let d = pre[59]; let mut f = 0u64; for k in 0..59 { f = (f + pre[k] * suf[k + 1]) % wm; }
            for s in [1u64, wm - 1] { // c = u*A + D with A = F + s*2D  (s = +1 or -1)
                let a = (f + 2 * s % wm * d) % wm; if a == 0 { continue; }
                let na = (wm - a) % wm; if jac(na, wm) != -1 { continue; }
                let u0 = (wm - d * inv(a, wm) % wm) % wm;
                let mut u = if u0 == 0 { wm as usize } else { u0 as usize }; // u0 != 0 since d != 0
                while u <= t { killed[u >> 3] |= 1 << (u & 7); u += w; } }
        } w += 2; }
        let mut out = std::io::BufWriter::new(std::fs::File::create(format!("surv_{}.txt", name)).unwrap());
        let (mut cand, mut surv) = (0u64, 0u64); let mut next = 10usize; 
        for u in 179..=t { if u % 4 == 3 && isprime(u) && !ws.contains(&(u as u64)) { cand += 1;
            if (killed[u >> 3] >> (u & 7)) & 1 == 0 { surv += 1; writeln!(out, "{}", u).unwrap(); } }
            if u == next { eprintln!("{} T={} cand {} surv {}", name, u, cand, surv); next *= 10; } }
        eprintln!("{} DONE T={} witness primes used {} candidates {} survivors {}", name, t, nw, cand, surv);
    }
}
