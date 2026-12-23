// wit2.rs : SECOND ROUTE for the witness kills of the generic cores of branch h = 173 (independent of wit_deep.gp).
// For every core M (60 primes) of generic/chunks/g_NN:  A = F(M) + 2M, B = F(M) - 2M  (F(M) = sum of M/p).
// A tail y needs yA + M and yB + M to be squares, hence M is a square modulo every prime divisor of A and of B.
// Kill tests (same order as the first route, so that the per-chunk counts can be compared):
//   A: Jacobi symbol (M|A) = -1;  A: smallest prime w < 10^6 with w | A, and (M|w) = -1 if it is the first such;
//   B: the same two tests.   [The first route breaks at the first prime factor f of c with (M|f) = -1.]
// Own code throughout: fixed 576-bit integers (9 limbs), F by the product rule F(Mp) = F(M)p + M, subtractive binary
// Jacobi symbol on 576-bit integers (no division), residues of A, B modulo w from 32-bit half-limbs and a table of
// 2^(32j) mod w, (M|w) by a binary Jacobi symbol AND by Euler's criterion (both must agree).
// Compared with: generic/rs/NN.s1 (survivors of the first route, a subsequence of the chunk) and NN.wd.log (counts).
// Usage: wit2 BRANCHDIR OUTDIR FIRST LAST [MAXLINES]      output: OUTDIR/NN.res (one line), OUTDIR/NN.cert2 (idx sign w; w = 0: Jacobi)
use std::cmp::Ordering; use std::io::Write;
const L: usize = 9; type Big = [u64; L];
fn mul_small(a: &mut Big, m: u64) { let mut c: u128 = 0; for i in 0..L { let t = (a[i] as u128) * (m as u128) + c; a[i] = t as u64; c = t >> 64; } assert!(c == 0); }
fn add(a: &mut Big, b: &Big) { let mut c = 0u64; for i in 0..L { let (s1, o1) = a[i].overflowing_add(b[i]); let (s2, o2) = s1.overflowing_add(c); a[i] = s2; c = (o1 as u64) + (o2 as u64); } assert!(c == 0); }
fn sub(a: &mut Big, b: &Big) { let mut c = 0u64; for i in 0..L { let (s1, o1) = a[i].overflowing_sub(b[i]); let (s2, o2) = s1.overflowing_sub(c); a[i] = s2; c = (o1 as u64) + (o2 as u64); } assert!(c == 0); }
fn cmp(a: &Big, b: &Big) -> Ordering { for i in (0..L).rev() { if a[i] != b[i] { return a[i].cmp(&b[i]); } } Ordering::Equal }
fn is_zero(a: &Big) -> bool { a.iter().all(|&x| x == 0) }
fn strip2(a: &mut Big) -> u32 { // remove all factors 2 (a != 0); returns their number
    let mut tot = 0u32;
    while a[0] == 0 { for i in 0..L - 1 { a[i] = a[i + 1]; } a[L - 1] = 0; tot += 64; }
    let k = a[0].trailing_zeros(); if k > 0 { for i in 0..L { let hi = if i + 1 < L { a[i + 1] } else { 0 }; a[i] = (a[i] >> k) | (hi << (64 - k)); } }
    tot + k }
fn jac_big(mut a: Big, mut n: Big) -> i32 { // Jacobi symbol (a|n), n odd > 0; 0 if gcd > 1
    assert!(n[0] & 1 == 1); let mut t = 1i32;
    loop { if is_zero(&a) { break; }
        let k = strip2(&mut a); if k & 1 == 1 { let m = n[0] & 7; if m == 3 || m == 5 { t = -t; } }
        if cmp(&a, &n) == Ordering::Less { std::mem::swap(&mut a, &mut n); if a[0] & 3 == 3 && n[0] & 3 == 3 { t = -t; } }
        sub(&mut a, &n); }
    let mut one = [0u64; L]; one[0] = 1; if n == one { t } else { 0 } }
fn jac64(mut a: u64, mut n: u64) -> i32 { let mut t = 1i32;
    loop { if a == 0 { break; } let k = a.trailing_zeros(); a >>= k; if k & 1 == 1 { let m = n & 7; if m == 3 || m == 5 { t = -t; } }
        if a < n { std::mem::swap(&mut a, &mut n); if a & 3 == 3 && n & 3 == 3 { t = -t; } } a -= n; }
    if n == 1 { t } else { 0 } }
fn powmod(mut b: u64, mut e: u64, m: u64) -> u64 { let mut r = 1u64; b %= m; while e > 0 { if e & 1 == 1 { r = r * b % m; } b = b * b % m; e >>= 1; } r }
fn halves(a: &Big) -> [u64; 2 * L] { let mut h = [0u64; 2 * L]; for i in 0..L { h[2 * i] = a[i] & 0xffff_ffff; h[2 * i + 1] = a[i] >> 32; } h }
fn parse(line: &str) -> Vec<u64> { line.split(|c: char| !c.is_ascii_digit()).filter(|s| !s.is_empty()).map(|s| s.parse().unwrap()).collect() }
fn nums_after(s: &str, key: &str) -> u64 { let i = s.find(key).unwrap() + key.len(); s[i..].split(|c: char| !c.is_ascii_digit()).find(|x| !x.is_empty()).unwrap().parse().unwrap() }
fn main() {
    let a: Vec<String> = std::env::args().collect(); let (dir, out) = (&a[1], &a[2]); let first: usize = a[3].parse().unwrap(); let last: usize = a[4].parse().unwrap();
    let maxl: usize = if a.len() > 5 { a[5].parse().unwrap() } else { usize::MAX };
    const LIM: usize = 1_000_000; let mut comp = vec![false; LIM]; let mut pr: Vec<u64> = Vec::new();
    for i in 2..LIM { if !comp[i] { if i > 2 { pr.push(i as u64); } let mut j = i * i; while j < LIM { comp[j] = true; j += i; } } }
    assert!(pr.len() == 78497); // odd primes below 10^6
    let mut rt = vec![0u64; pr.len() * 2 * L]; for (k, &p) in pr.iter().enumerate() { let mut r = 1u64; for j in 0..2 * L { rt[k * 2 * L + j] = r; r = (r << 32) % p; } }
    for ch in first..=last { let t0 = std::time::Instant::now();
        let cs = std::fs::read_to_string(format!("{}/generic/chunks/g_{:02}", dir, ch)).unwrap();
        let ss = std::fs::read_to_string(format!("{}/generic/rs/{:02}.s1", dir, ch)).unwrap();
        let lg = std::fs::read_to_string(format!("{}/generic/rs/{:02}.wd.log", dir, ch)).unwrap();
        let surv: Vec<Vec<u64>> = ss.lines().map(parse).collect(); let mut sp = 0usize;
        let mut cert = std::io::BufWriter::new(std::fs::File::create(format!("{}/{:02}.cert2.part", out, ch)).unwrap());
        let (mut n, mut k_j, mut k_f, mut maxw, mut wdk, mut wds, mut notconf, mut extra) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
        for (idx, line) in cs.lines().enumerate() { if idx >= maxl { break; } let c = parse(line); n += 1;
            assert!(c.len() == 60 && c.windows(2).all(|w| w[0] < w[1]) && c[0] == 2);
            let in_s1 = sp < surv.len() && surv[sp] == c; if in_s1 { sp += 1; wds += 1; } else { wdk += 1; }
            let mut m: Big = [0; L]; m[0] = 1; let mut f: Big = [0; L];
            for &p in &c { mul_small(&mut f, p); add(&mut f, &m); mul_small(&mut m, p); } // F(Mp) = F(M) p + M
            let mut m2 = m; mul_small(&mut m2, 2); let mut ca = f; add(&mut ca, &m2); assert!(cmp(&f, &m2) == Ordering::Greater); let mut cb = f; sub(&mut cb, &m2);
            assert!(ca[L - 1] >> 62 == 0);
            // result: (why, sign, w)   why 0 = alive, 1 = Jacobi, 2 = prime witness
            let ja = jac_big(m, ca); assert!(ja != 0);
            let mut res = (0u8, 0i8, 0u64);
            if ja == -1 { res = (1, 1, 0); } else {
                let jb = jac_big(m, cb); assert!(jb != 0);
                let (hm, hf) = (halves(&m), halves(&f)); let mut wb = 0u64; let mut wa = 0u64;
                for (k, &p) in pr.iter().enumerate() { let r = &rt[k * 2 * L..(k + 1) * 2 * L]; let (mut sm, mut sf) = (0u64, 0u64);
                    for j in 0..2 * L { sm += hm[j] * r[j]; sf += hf[j] * r[j]; }
                    let rm = sm % p; let rf = sf % p; let za = (rf + 2 * rm) % p == 0; let zb = (rf + 2 * (p - rm)) % p == 0;
                    if !(za || (zb && wb == 0 && jb != -1)) { continue; }
                    assert!(rm != 0); let j = jac64(rm, p); let e = powmod(rm, (p - 1) / 2, p); assert!((j == 1 && e == 1) || (j == -1 && e == p - 1));
                    if za && j == -1 { wa = p; break; } if zb && wb == 0 && j == -1 { wb = p; } }
                if wa != 0 { res = (2, 1, wa); } else if jb == -1 { res = (1, -1, 0); } else if wb != 0 { res = (2, -1, wb); } }
            if res.0 == 1 { k_j += 1; } if res.0 == 2 { k_f += 1; if res.2 > maxw { maxw = res.2; } }
            if res.0 != 0 { writeln!(cert, "{} {} {}", idx + 1, res.1, res.2).unwrap(); }
            if !in_s1 && res.0 == 0 { notconf += 1; println!("NOT CONFIRMED chunk {} line {}", ch, idx + 1); }
            if in_s1 && res.0 != 0 { extra += 1; println!("EXTRA KILL chunk {} line {}", ch, idx + 1); } }
        let full = maxl == usize::MAX; let sub_ok = !full || sp == surv.len();
        let (lj, lf, ls, lw, ln) = (nums_after(&lg, "killed: Jacobi"), nums_after(&lg, "1000000 :"), nums_after(&lg, "survivors"), nums_after(&lg, "witness used"), nums_after(&lg, "cores in"));
        let logeq = full && lj == k_j && lf == k_f && ls == n - k_j - k_f && lw == maxw && ln == n;
        cert.flush().unwrap(); drop(cert); std::fs::rename(format!("{}/{:02}.cert2.part", out, ch), format!("{}/{:02}.cert2", out, ch)).unwrap();
        let s = format!("chunk {:02} cores {} first-route killed {} survivors {} | second route: Jacobi {} prime {} maxw {} alive {} | killed-not-confirmed {} survivor-killed {} s1-subsequence {} | log: J {} F {} surv {} maxw {} counts-equal {} | {:.0}s",
            ch, n, wdk, wds, k_j, k_f, maxw, n - k_j - k_f, notconf, extra, sub_ok, lj, lf, ls, lw, logeq, t0.elapsed().as_secs_f64());
        println!("{}", s); std::fs::write(format!("{}/{:02}.res", out, ch), s + "\n").unwrap(); }
}
