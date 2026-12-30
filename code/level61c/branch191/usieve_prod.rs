// usieve_prod.rs (build191/usieve_g1, 2026-12-26): production u-sieve, witness bound T up to 2^50, SAME kill rule as
// branch181/tails/src/usieve.rs (and speed191/src/usieve_seg.rs, from which the arithmetic is taken unchanged).
// Rule: a prime u (u not in W, u > h, ULO <= u <= UHI, u in CLASS mod 4 or CLASS 0) is KILLED if some prime w <= T, w odd, w not in W,
// w != u, has w | u*A + D with A = F(W) + s*2*D (s = +-1, D = prod W, F = sum D/p) and (-A | w) = -1.
// Usage: usieve_prod WFILE CLASS T ULO UHI > survivors      stderr: "DONE cls C T T u in [ULO, UHI] cand X surv Y"
// Environment: BRANCH_H (required, no default); CKPT=file (checkpoint every CKPT_EVERY segments, default 64, atomic .part + rename,
//   header = magic, h, T, UHI, hash of W, next w; a header that does not match THIS run is a panic, never a silent restart);
//   OUT=file (output written to OUT.part then renamed); RSS_MAX_KB (default 6000000; RSS read with ps every 8 segments, exit 3 above).
// Strict loader: WFILE must hold exactly 59 distinct primes in ascending order, separated only by blanks, commas, brackets, newlines;
//   it must contain every prime < h and not h; CLASS in {0,1,3}; T an exact integer (1e9 style allowed if integral), 2^32 > UHI >= ULO, UHI <= T < 2^50.
use std::convert::TryInto;
use std::io::Write;
fn jac(mut a: u64, mut n: u64) -> i32 { a %= n; let mut r = 1;
    while a != 0 { while a % 2 == 0 { a /= 2; let m = n % 8; if m == 3 || m == 5 { r = -r; } }
        std::mem::swap(&mut a, &mut n); if a % 4 == 3 && n % 4 == 3 { r = -r; } a %= n; }
    if n == 1 { r } else { 0 } }
fn inv(a: u64, m: u64) -> u64 { let (mut t, mut nt, mut r, mut nr) = (0i128, 1i128, m as i128, a as i128);
    while nr != 0 { let q = r / nr; let x = t - q * nt; t = nt; nt = x; let y = r - q * nr; r = nr; nr = y; }
    if t < 0 { t += m as i128; } t as u64 }
#[inline(always)] fn mm(a: u64, b: u64, m: u64, minv: f64) -> u64 {
    let q = ((a as f64) * (b as f64) * minv) as u64; let r = a.wrapping_mul(b).wrapping_sub(q.wrapping_mul(m)) as i64;
    let mut r = r; while r < 0 { r += m as i64; } while r >= m as i64 { r -= m as i64; } r as u64 }
fn die(m: &str) -> ! { eprintln!("usieve_prod: {}", m); std::process::exit(2) }
fn parse_int(s: &str, what: &str) -> u64 {
    if let Ok(v) = s.parse::<u64>() { return v; }
    let f: f64 = s.parse().unwrap_or_else(|_| die(&format!("{} not a number: {}", what, s)));
    if !(f >= 0.0) || f != f.floor() || f >= 9.0e15 { die(&format!("{} not an exact integer: {}", what, s)); }
    f as u64 }
fn rss_kb() -> u64 { let o = std::process::Command::new("ps").args(["-o", "rss=", "-p", &std::process::id().to_string()]).output().ok();
    o.and_then(|o| String::from_utf8(o.stdout).ok()).and_then(|s| s.trim().parse().ok()).unwrap_or(0) }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 6 { die("usage: usieve_prod WFILE CLASS T ULO UHI"); }
    let txt = std::fs::read_to_string(&a[1]).unwrap_or_else(|e| die(&format!("cannot read {}: {}", a[1], e)));
    if txt.chars().any(|c| !(c.is_ascii_digit() || " ,[]\n\r\t".contains(c))) { die("W file has a character other than digits, blanks, commas, brackets"); }
    let ws: Vec<u64> = txt.split(|c: char| !c.is_ascii_digit()).filter(|s| !s.is_empty()).map(|s| s.parse().unwrap_or_else(|_| die("bad number in W file"))).collect();
    let h: u64 = std::env::var("BRANCH_H").unwrap_or_else(|_| die("BRANCH_H not set (source hconf.sh)")).parse().unwrap_or_else(|_| die("BRANCH_H"));
    let isp0 = |n: u64| n >= 2 && (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0);
    if !(ws.len() == 59 && ws[0] == 2 && ws.windows(2).all(|p| p[0] < p[1]) && !ws.contains(&h)) { die(&format!("W must be 59 ascending primes without h = {}", h)); }
    if !ws.iter().all(|&p| isp0(p)) { die("W has a non-prime"); }
    if !(2..h).filter(|&n| isp0(n)).all(|p| ws.contains(&p)) { die(&format!("W must contain every prime below h = {}", h)); }
    let cls: u64 = a[2].parse().unwrap_or_else(|_| die("CLASS")); if !(cls == 0 || cls == 1 || cls == 3) { die("CLASS must be 0, 1 or 3"); }
    let t = parse_int(&a[3], "T"); let ulo = parse_int(&a[4], "ULO") as usize; let uhi = parse_int(&a[5], "UHI") as usize;
    if !(ulo <= uhi && (uhi as u64) <= t && (uhi as u64) < (1u64 << 32) && t < (1u64 << 50)) { die("need ULO <= UHI <= T, UHI < 2^32, T < 2^50"); }
    let rss_max: u64 = std::env::var("RSS_MAX_KB").ok().and_then(|s| s.parse().ok()).unwrap_or(6_000_000);
    let wh = ws.iter().fold(0xcbf29ce484222325u64, |x, &p| (x ^ p).wrapping_mul(0x100000001b3));
    let sm = ((t as f64).sqrt() as usize + 2).max(uhi + 1);
    let mut comp = vec![false; sm + 1]; let mut i = 2; while i * i <= sm { if !comp[i] { let mut j = i * i; while j <= sm { comp[j] = true; j += i; } } i += 1; }
    let isprime_small = |n: usize| n >= 2 && n <= sm && !comp[n];
    let base_primes: Vec<u64> = (3..=((t as f64).sqrt() as usize + 1)).filter(|&n| isprime_small(n)).map(|n| n as u64).collect();
    let mut killed = vec![0u8; uhi / 8 + 2]; let wsmax = ws[58];
    let seg: u64 = 1 << 24;
    let ck = std::env::var("CKPT").ok(); let every: u64 = std::env::var("CKPT_EVERY").ok().and_then(|s| s.parse().ok()).unwrap_or(64);
    let mut lo: u64 = 3; const HDR: usize = 4 + 5 * 8;
    if let Some(f) = &ck { if let Ok(b) = std::fs::read(f) {
        if b.len() != HDR + killed.len() || &b[..4] != b"UCK1" { die("checkpoint has the wrong size or magic: refusing to resume"); }
        let g = |k: usize| u64::from_le_bytes(b[4 + 8 * k..12 + 8 * k].try_into().unwrap());
        if g(0) != h || g(1) != t || g(2) != uhi as u64 || g(3) != wh { die("checkpoint belongs to another (h, T, UHI, W): refusing to resume"); }
        lo = g(4); killed.copy_from_slice(&b[HDR..]); eprintln!("resume from w >= {}", lo); } }
    let mut segbuf = vec![false; seg as usize]; let mut nseg = 0u64;
    while lo <= t {
        let hi = (lo + seg - 1).min(t); for x in segbuf.iter_mut() { *x = false; }
        for &p in &base_primes { if p * p > hi { break; } let mut m = ((lo + p - 1) / p) * p; if m < p * p { m = p * p; } while m <= hi { segbuf[(m - lo) as usize] = true; m += p; } }
        let mut w = lo | 1;
        while w <= hi { if !segbuf[(w - lo) as usize] && (w > wsmax || !ws.contains(&w)) {
            let wm = w; let minv = 1.0 / wm as f64;
            let mut pre = 1u64; let mut f = 0u64;
            for &q in ws.iter() { let r = if q < wm { q } else { q % wm }; f = mm(f, r, wm, minv) + pre; if f >= wm { f -= wm; } pre = mm(pre, r, wm, minv); }
            let d = pre;
            for s in [1u64, wm - 1] {
                let aa = (f + mm(2 * s % wm, d, wm, minv)) % wm; if aa == 0 { continue; }
                if jac((wm - aa) % wm, wm) != -1 { continue; }
                let u0 = (wm - mm(d, inv(aa, wm), wm, minv)) % wm;
                let mut u: u64 = if u0 == 0 { wm } else { u0 };
                while u <= uhi as u64 { if u != w { killed[(u >> 3) as usize] |= 1 << (u & 7); } u += w; } }
        } w += 2; }
        lo = hi + 1; nseg += 1;
        if nseg % 8 == 0 { let r = rss_kb(); if r > rss_max { eprintln!("usieve_prod: RSS {} KB above RSS_MAX_KB {}: stopping (checkpoint kept)", r, rss_max); std::process::exit(3); } }
        if let Some(f) = &ck { if nseg % every == 0 || lo > t { let mut b = b"UCK1".to_vec();
            for v in [h, t, uhi as u64, wh, lo] { b.extend_from_slice(&v.to_le_bytes()); } b.extend_from_slice(&killed);
            let tmp = format!("{}.part", f); std::fs::write(&tmp, &b).unwrap(); std::fs::rename(&tmp, f).unwrap(); } }
    }
    let outp = std::env::var("OUT").ok();
    let mut buf: Vec<u8> = Vec::new();
    let (mut cand, mut surv) = (0u64, 0u64);
    for u in ulo.max(h as usize + 1)..=uhi { if isprime_small(u) && !ws.contains(&(u as u64)) && (cls == 0 || u as u64 % 4 == cls) { cand += 1;
        if (killed[u >> 3] >> (u & 7)) & 1 == 0 { surv += 1; writeln!(buf, "{}", u).unwrap(); } } }
    match outp { Some(p) => { let tmp = format!("{}.part", p); std::fs::write(&tmp, &buf).unwrap(); std::fs::rename(&tmp, &p).unwrap(); }
                 None => { std::io::stdout().lock().write_all(&buf).unwrap(); } }
    eprintln!("DONE cls {} T {} u in [{}, {}] cand {} surv {}", cls, t, ulo, uhi, cand, surv);
}
