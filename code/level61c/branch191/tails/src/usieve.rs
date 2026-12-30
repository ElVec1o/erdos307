// usieve.rs (branch181; = usieve179.rs with h from BRANCH_H): the u-sieve of branch173/sieve/usieve.rs (same kill rule, same arithmetic) for any 59-set W read from a file.
// A prime u (u not in W, u != h, h < ULO or the loop starts at h + 1, ULO <= u <= UHI, u in the allowed class mod 4) is KILLED if some prime witness w <= T, w not in W,
// w != u, has w | c = u*A + D with A = F(W) + s*2*D (s = +1 or -1; D = prod W, F = sum D/p), and (-A | w) = -1.  Then for every y,
// y*c + M = M = D*u (mod w) is a non-residue, so N' + 2N (s = +1) or N' - 2N (s = -1), both squares for a two-cycle (a+b)^2, (a-b)^2,
// is not a square.  Usage: usieve179 WFILE CLASS T ULO UHI > survivors   (CLASS 1, 3 or 0 = any odd; WFILE: one line, 59 primes)
// Prints the surviving u, one per line, and on stderr "DONE cand X surv Y".
use std::io::Write;
fn jac(mut a: u64, mut n: u64) -> i32 { a %= n; let mut r = 1;
    while a != 0 { while a % 2 == 0 { a /= 2; let m = n % 8; if m == 3 || m == 5 { r = -r; } }
        std::mem::swap(&mut a, &mut n); if a % 4 == 3 && n % 4 == 3 { r = -r; } a %= n; }
    if n == 1 { r } else { 0 } }
fn inv(a: u64, m: u64) -> u64 { let (mut t, mut nt, mut r, mut nr) = (0i64, 1i64, m as i64, a as i64);
    while nr != 0 { let q = r / nr; let x = t - q * nt; t = nt; nt = x; let y = r - q * nr; r = nr; nr = y; }
    if t < 0 { t += m as i64; } t as u64 }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let ws: Vec<u64> = std::fs::read_to_string(&a[1]).unwrap().split(|c: char| !c.is_ascii_digit()).filter(|s| !s.is_empty()).map(|s| s.parse().unwrap()).collect();
    let h: u64 = std::env::var("BRANCH_H").expect("BRANCH_H not set (source hconf.sh)").parse().expect("BRANCH_H");
    let isp0 = |n: u64| n >= 2 && (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0);
    assert!(ws.len() == 59 && ws[0] == 2 && ws.windows(2).all(|p| p[0] < p[1]) && !ws.contains(&h), "W must be 59 ascending primes without h = {}", h);
    assert!((2..h).filter(|&n| isp0(n)).all(|p| ws.contains(&p)), "W must contain every prime below h = {}", h);
    let cls: u64 = a[2].parse().unwrap(); let t: usize = a[3].parse().unwrap(); let ulo: usize = a[4].parse().unwrap(); let uhi: usize = a[5].parse().unwrap();
    assert!(uhi <= t && t < (1usize << 32));
    let mut comp = vec![0u8; t / 16 + 2];
    let isc = |c: &Vec<u8>, i: usize| (c[i >> 3] >> (i & 7)) & 1 == 1;
    let mut i = 1; while (2 * i + 1) * (2 * i + 1) <= t { if !isc(&comp, i) { let p = 2 * i + 1; let mut j = (p * p - 1) / 2; while 2 * j + 1 <= t { comp[j >> 3] |= 1 << (j & 7); j += p; } } i += 1; }
    let isprime = |n: usize| n == 2 || (n % 2 == 1 && n >= 3 && n <= t && !isc(&comp, (n - 1) / 2));
    let mut killed = vec![0u8; t / 8 + 2];
    let mut pre = vec![1u64; 60]; let mut suf = vec![1u64; 60];
    let mut w = 3usize;
    while w <= t { if isprime(w) && !ws.contains(&(w as u64)) {
        let wm = w as u64;
        for k in 0..59 { pre[k + 1] = pre[k] * (ws[k] % wm) % wm; } suf[59] = 1; for k in (0..59).rev() { suf[k] = suf[k + 1] * (ws[k] % wm) % wm; }
        let d = pre[59]; let mut f = 0u64; for k in 0..59 { f = (f + pre[k] * suf[k + 1]) % wm; }
        for s in [1u64, wm - 1] {
            let aa = (f + 2 * s % wm * d) % wm; if aa == 0 { continue; }
            if jac((wm - aa) % wm, wm) != -1 { continue; }
            let u0 = (wm - d * inv(aa, wm) % wm) % wm;
            let mut u = if u0 == 0 { wm as usize } else { u0 as usize };
            while u <= t { if u != w { killed[u >> 3] |= 1 << (u & 7); } u += w; } }
    } w += 2; }
    let so = std::io::stdout(); let mut out = std::io::BufWriter::new(so.lock());
    let (mut cand, mut surv) = (0u64, 0u64);
    for u in ulo.max(h as usize + 1)..=uhi { if isprime(u) && !ws.contains(&(u as u64)) && (cls == 0 || u as u64 % 4 == cls) { cand += 1;
        if (killed[u >> 3] >> (u & 7)) & 1 == 0 { surv += 1; writeln!(out, "{}", u).unwrap(); } } }
    eprintln!("DONE cls {} T {} u in [{}, {}] cand {} surv {}", cls, t, ulo, uhi, cand, surv);
}
