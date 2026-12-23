// usieve2.rs : SECOND IMPLEMENTATION of the u-sieve of branch h = 173 (families W2, W3), independent of sieve/usieve.rs.
// Definition (COVERAGE.md section 2, usieve.rs header): u prime, u = 3 mod 4, 179 <= u <= T, u not in W, is KILLED iff there is an odd
// prime w <= T, w not in W, with  w | c  for c = F(M) + 2M or F(M) - 2M  (M = D u, D = prod W, F(M) = u F(W) + D)  and (M|w) = -1.
// Route here (different from usieve.rs): A+ = F(W) + 2D, A- = F(W) - 2D and D are exact 448-bit integers, reduced modulo w through
// 32-bit half-limbs (usieve.rs: prefix/suffix products of the 59 primes mod w); the class u0 = -D / A mod w by Fermat's inverse
// (usieve.rs: extended Euclid); the symbol (M|w) = (D u0 | w) by Euler's criterion (usieve.rs: Jacobi symbol of -A).
// Then, for EVERY killed u <= TV, the recorded witness (sign, w) is re-verified directly from the definition: M mod w as the product
// of the 60 primes, F(M) mod w as the sum over k of the products of the other 59 primes (O(60^2) products), w | F +- 2M, and the
// Jacobi symbol (M mod w | w) = -1 by a binary algorithm; w is a prime by the sieve of Eratosthenes and by trial division.
// Usage: usieve2 T TV SURV_W2 SURV_W3      (T = 100000000, TV = 30000000)
const L: usize = 7; type Big = [u64; L];
fn mul_small(a: &mut Big, m: u64) { let mut c: u128 = 0; for i in 0..L { let t = (a[i] as u128) * (m as u128) + c; a[i] = t as u64; c = t >> 64; } assert!(c == 0); }
fn add(a: &mut Big, b: &Big) { let mut c = 0u64; for i in 0..L { let (s1, o1) = a[i].overflowing_add(b[i]); let (s2, o2) = s1.overflowing_add(c); a[i] = s2; c = (o1 as u64) + (o2 as u64); } assert!(c == 0); }
fn sub(a: &mut Big, b: &Big) { let mut c = 0u64; for i in 0..L { let (s1, o1) = a[i].overflowing_sub(b[i]); let (s2, o2) = s1.overflowing_sub(c); a[i] = s2; c = (o1 as u64) + (o2 as u64); } assert!(c == 0); }
fn halves(a: &Big) -> [u64; 2 * L] { let mut h = [0u64; 2 * L]; for i in 0..L { h[2 * i] = a[i] & 0xffff_ffff; h[2 * i + 1] = a[i] >> 32; } h }
fn powmod(mut b: u64, mut e: u64, m: u64) -> u64 { let mut r = 1u64; b %= m; while e > 0 { if e & 1 == 1 { r = r * b % m; } b = b * b % m; e >>= 1; } r }
fn jac64(mut a: u64, mut n: u64) -> i32 { let mut t = 1i32;
    loop { if a == 0 { break; } let k = a.trailing_zeros(); a >>= k; if k & 1 == 1 { let m = n & 7; if m == 3 || m == 5 { t = -t; } }
        if a < n { std::mem::swap(&mut a, &mut n); if a & 3 == 3 && n & 3 == 3 { t = -t; } } a -= n; }
    if n == 1 { t } else { 0 } }
fn trial_prime(n: u64) -> bool { if n < 2 { return false; } if n % 2 == 0 { return n == 2; } let mut d = 3; while d * d <= n { if n % d == 0 { return false; } d += 2; } true }
fn main() {
    let a: Vec<String> = std::env::args().collect(); let t: usize = a[1].parse().unwrap(); let tv: usize = a[2].parse().unwrap();
    let mut comp = vec![false; t + 1]; comp[0] = true; comp[1] = true;
    let mut i = 2; while i * i <= t { if !comp[i] { let mut j = i * i; while j <= t { comp[j] = true; j += i; } } i += 1; }
    let small: Vec<u64> = (2..=167u64).filter(|&n| trial_prime(n)).collect(); assert!(small.len() == 39);
    let fams: [(&str, [u64; 20]); 2] = [("W2", [179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 283]),
                                         ("W3", [179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 281, 283])];
    for (fi, (name, tail)) in fams.iter().enumerate() { let t0 = std::time::Instant::now();
        let mut ws = small.clone(); ws.extend(tail.iter()); assert!(ws.len() == 59 && ws.iter().all(|&p| trial_prime(p)) && ws.windows(2).all(|x| x[0] < x[1]));
        let mut d: Big = [0; L]; d[0] = 1; let mut f: Big = [0; L]; for &p in &ws { mul_small(&mut f, p); add(&mut f, &d); mul_small(&mut d, p); }
        let mut d2 = d; mul_small(&mut d2, 2); let mut ap = f; add(&mut ap, &d2); let mut am = f; sub(&mut am, &d2); // S(W) > 2, so A- > 0 (sub asserts)
        assert!(ap[L - 1] >> 60 == 0);
        let (hd, hp, hm) = (halves(&d), halves(&ap), halves(&am));
        let mut killed = vec![0u8; t / 8 + 1]; let mut wit = vec![0u32; tv / 4 + 1]; let mut sgn = vec![0i8; tv / 4 + 1]; let mut nw = 0u64;
        for w in (3..=t).step_by(2) { if comp[w] || ws.contains(&(w as u64)) { continue; } let wm = w as u64; nw += 1;
            let (mut sd, mut sp, mut sm) = (0u128, 0u128, 0u128); let mut r = 1u64;
            for j in 0..2 * L { sd += (hd[j] * r) as u128; sp += (hp[j] * r) as u128; sm += (hm[j] * r) as u128; r = (r << 32) % wm; }
            let dm = (sd % wm as u128) as u64; assert!(dm != 0);
            for (s, av) in [(1i8, (sp % wm as u128) as u64), (-1i8, (sm % wm as u128) as u64)] { if av == 0 { continue; }
                let u0 = (wm - dm) * powmod(av, wm - 2, wm) % wm; assert!(u0 != 0 && (u0 * av + dm) % wm == 0);
                if powmod(dm * u0 % wm, (wm - 1) / 2, wm) != wm - 1 { continue; }
                let mut u = u0 as usize; while u <= t { if killed[u >> 3] >> (u & 7) & 1 == 0 { killed[u >> 3] |= 1 << (u & 7); if u <= tv && u % 4 == 3 { wit[u / 4] = w as u32; sgn[u / 4] = s; } } u += w; } } }
        // compare with the survivor file of the first implementation
        let file: Vec<usize> = std::fs::read_to_string(&a[3 + fi]).unwrap().lines().map(|l| l.trim().parse().unwrap()).collect();
        let (mut cand, mut surv, mut candv, mut survv, mut fp, mut diff) = (0u64, 0u64, 0u64, 0u64, 0usize, 0u64);
        let (mut ver, mut bad) = (0u64, 0u64);
        for u in (179..=t).step_by(2) { if u % 4 != 3 || comp[u] || ws.contains(&(u as u64)) { continue; } cand += 1; if u <= tv { candv += 1; }
            let k = killed[u >> 3] >> (u & 7) & 1 == 1; let inf = fp < file.len() && file[fp] == u; if inf { fp += 1; }
            if !k { surv += 1; if u <= tv { survv += 1; } }
            if k == inf { diff += 1; if diff <= 20 { println!("{} DIFFERENCE at u = {}: second {} first-file {}", name, u, if k { "killed" } else { "survivor" }, if inf { "survivor" } else { "killed" }); } }
            if k && u <= tv { // direct verification from the definition
                let w = wit[u / 4] as u64; let s = sgn[u / 4]; let mut c: Vec<u64> = ws.iter().map(|&p| p % w).collect(); c.push(u as u64 % w);
                let mut mm = 1u64; for &x in &c { mm = mm * x % w; }
                let mut ff = 0u64; for kk in 0..60 { let mut pd = 1u64; for (j, &x) in c.iter().enumerate() { if j != kk { pd = pd * x % w; } } ff = (ff + pd) % w; }
                let cz = if s == 1 { (ff + 2 * mm) % w } else { (ff + 2 * (w - mm)) % w };
                let ok = w >= 3 && w as usize <= t && (s == 1 || s == -1) && trial_prime(w) && !ws.contains(&w) && w != u as u64 && cz == 0 && jac64(mm, w) == -1;
                if ok { ver += 1; } else { bad += 1; if bad <= 20 { println!("{} BAD WITNESS u = {} w = {} sign {}", name, u, w, s); } } } }
        println!("{} T = {} witness primes {} | candidates {} survivors {} file lines {} file consumed {} differences {} | u <= {}: candidates {} survivors {} killed {} directly verified {} bad {} | {:.0}s",
            name, t, nw, cand, surv, file.len(), fp == file.len(), diff, tv, candv, survv, candv - survv, ver, bad, t0.elapsed().as_secs_f64()); }
}
