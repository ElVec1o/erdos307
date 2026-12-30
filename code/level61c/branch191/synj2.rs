// synj2.rs : production syndrome join (build191/synj, 2026-12-26).  Successor of speed191/src/synj.rs (prototype, CHECKED vs the wheel).
// Finds every PRIME y in [max(lo,175), L], y not in M, with  y = y8(M) (mod 8)  and  (y|p) = c_p(M) for every odd p in M, for every core M.
// Strict: env BRANCH_H (h) and CORE_N=60 are REQUIRED (no default); every non-empty line of CORES must be a core of exactly 60 ascending
// primes, 2 first, containing every odd prime < h and not h, all < 2^32 (u32 cores; was u16); anything else panics naming file and line.  CORES may be "-" (stdin).
//   synj2 join CORES L [lo=L0] [out=FILE] [ckpt=FILE] [blk=RANGE] [plant=N] [seed=S] [plantout=F] [brute=1] [rss=GB]
//   (ckpt requires out; results go to FILE.part, one checkpoint per block of RANGE integers, atomic ckpt.tmp -> mv; DONE -> mv FILE.part FILE)
// Changes vs the prototype (idea191_fable2 section 1): 2^21-odd segments with stored next offsets; key stage in batches of CH primes so the
// probes of the 2^BB-bit target bitmap are independent loads (memory-level parallelism); compact cores ([u16;60], c recomputed on a hit).
#![allow(unexpected_cfgs)]
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::collections::HashMap;
const G39: [&[usize]; 17] = [&[0,1,2,3], &[4,5,6], &[7,8,9], &[10,11,12], &[13,14], &[15,16], &[17,18], &[19,20], &[21,22], &[23,24], &[25,26], &[27,28], &[29,30], &[31,32], &[33,34], &[35,36], &[37,38]];
fn seglog() -> u32 { std::env::var("SYNJ_SEGLOG").ok().and_then(|s| s.parse().ok()).unwrap_or(21) } // log2 odd numbers per segment (default 21 = 256 KB of bits)
const CH: usize = 512;
fn pow_mod(a: u64, mut e: u64, m: u64) -> u64 { let mut r: u128 = 1; let mm = m as u128; let mut b = (a % m) as u128; while e > 0 { if e & 1 == 1 { r = r * b % mm; } b = b * b % mm; e >>= 1; } r as u64 }
fn leg(a: u64, p: u64) -> i32 { let (mut a, mut n) = (a % p, p); if a == 0 { return 0; } let mut t = 1i32; while a != 0 { while a % 2 == 0 { a /= 2; let r = n % 8; if r == 3 || r == 5 { t = -t; } } std::mem::swap(&mut a, &mut n); if a % 4 == 3 && n % 4 == 3 { t = -t; } a %= n; } if n == 1 { t } else { 0 } }
fn is_prime(n: u64) -> bool { if n < 2 { return false; } for p in [2u64,3,5,7,11,13,17,19,23,29,31,37] { if n % p == 0 { return n == p; } }
    let (mut d, mut s) = (n - 1, 0); while d % 2 == 0 { d /= 2; s += 1; }
    'w: for a in [2u64,3,5,7,11,13,17,19,23,29,31,37] { let mut x = pow_mod(a, d, n); if x == 1 || x == n - 1 { continue; }
        for _ in 1..s { x = ((x as u128 * x as u128) % n as u128) as u64; if x == n - 1 { continue 'w; } } return false; } true }
fn small_primes(n: u64) -> Vec<u64> { let n = n as usize; let mut s = vec![true; n + 1]; let mut v = vec![]; for i in 2..=n { if s[i] { v.push(i as u64); let mut j = i * i; while j <= n { s[j] = false; j += i; } } } v }
extern "C" { fn getrusage(who: i32, r: *mut [i64; 18]) -> i32; }
fn rus() -> (f64, f64) { let mut r = [0i64; 18]; unsafe { getrusage(0, &mut r); } (r[0] as f64 + (r[1] & 0xffffffff) as f64 * 1e-6, r[4] as f64 / 1e9) }
#[cfg(mutant)] fn mutant() -> u32 { std::env::var("SYNJ_MUTANT").ok().and_then(|s| s.parse().ok()).unwrap_or(0) }
#[cfg(not(mutant))] #[inline(always)] fn mutant() -> u32 { 0 }
fn fnv(h: &mut u64, x: u64) { for i in 0..8 { *h ^= (x >> (8 * i)) & 255; *h = h.wrapping_mul(0x100000001b3); } }
#[inline(always)] fn fm(x: u32, m: u32, mg: u64) -> u32 { let low = mg.wrapping_mul(x as u64); ((low as u128 * m as u128) >> 64) as u32 }

struct Cfg { h: u64, kp: Vec<u64>, nk: usize, groups: Vec<Vec<usize>> }
fn cfg_from_env() -> Cfg {
    let h: u64 = std::env::var("BRANCH_H").expect("BRANCH_H not set (source hconf.sh)").parse().expect("BRANCH_H");
    let cn: usize = std::env::var("CORE_N").expect("CORE_N not set (source hconf.sh)").parse().expect("CORE_N");
    assert!(cn == 60, "CORE_N = {} but synj2 is for cores of 60 primes (|U| = 61)", cn);
    assert!(is_prime(h) && h >= 179 && h < 400, "BRANCH_H = {} not a prime in [179, 400)", h);
    let kp: Vec<u64> = small_primes(h).into_iter().filter(|&p| p > 2 && p < h).collect();
    let nk = kp.len(); assert!(nk >= 39 && nk + 2 <= 62);
    let mut groups: Vec<Vec<usize>> = G39.iter().map(|g| g.to_vec()).collect();
    let mut i = 39; while i < nk { let e = (i + 2).min(nk); groups.push((i..e).collect()); i = e; }
    Cfg { h, kp, nk, groups }
}
// WIDE CORES (2026-12-27): primes are stored as u32 (was u16, which failed on tails cores with a tail prime u up to U1_F = 1e7).  Bound: every core prime < 2^32
// (checked at load).  Exactness for p < 2^32: leg/core_c multiply two residues < p < 2^32 in u64 (< 2^64); pow_mod/is_prime use u128; y <= LCUT = 8e12 < 2^43 is u64;
// the key stage uses only key primes < h < 400 (tabs, u32 fm) and never a core prime other than by binary search / leg(y, p) with p u64.
// SYNJ_MUTANT 7 (cfg mutant): truncate each loaded prime to 16 bits; 8: wrong cast in core_c (prod via u32 multiply); 9: u32 overflow product in core_c.
fn load_cores(path: &str, cfg: &Cfg) -> Vec<[u32; 60]> {
    let rd: Box<dyn Read> = if path == "-" { Box::new(std::io::stdin()) } else { Box::new(std::fs::File::open(path).unwrap_or_else(|e| panic!("open {}: {}", path, e))) };
    let mut v: Vec<[u32; 60]> = vec![]; let mut ln = 0;
    for line in BufReader::with_capacity(1 << 20, rd).lines() { let line = line.unwrap(); ln += 1;
        let t = line.trim().trim_start_matches('[').trim_end_matches(']'); if t.is_empty() { continue; }
        let mut c = [0u32; 60]; let mut n = 0;
        for s in t.split(',') { let x: u64 = s.trim().parse().unwrap_or_else(|_| panic!("{} line {}: not a number", path, ln));
            assert!(n < 60 && x <= u32::MAX as u64, "{} line {}: more than 60 primes or prime >= 2^32 (u32 core storage)", path, ln); c[n] = if mutant() == 7 { x as u16 as u32 } else { x as u32 }; n += 1; }
        assert!(n == 60, "{} line {}: {} primes, expected 60 (MIXED OR WRONG-SIZE INPUT)", path, ln, n);
        assert!(c[0] == 2 && c.windows(2).all(|w| w[0] < w[1]), "{} line {}: not ascending from 2", path, ln);
        for &p in &cfg.kp { assert!(c.binary_search(&(p as u32)).is_ok(), "{} line {}: core lacks key prime {} (core of another branch?)", path, ln, p); }
        assert!(c.binary_search(&(cfg.h as u32)).is_err(), "{} line {}: core contains h = {}", path, ln, cfg.h);
        v.push(c); }
    assert!(!v.is_empty(), "{}: no cores", path); v
}
// c_i = (prod_{j != i} pr_j | pr_i) for i >= 1; y8 from the mod-8 condition (unique)
fn core_c(pr: &[u32; 60], i: usize) -> i32 { let p = if mutant() == 8 { pr[i] as u16 as u64 } else { pr[i] as u64 }; let mut prod = 1u64;
    for j in 0..60 { if j != i { prod = if mutant() == 9 { (prod as u32).wrapping_mul((pr[j] as u64 % p) as u32) as u64 % p } else { prod * (pr[j] as u64 % p) % p }; } } let l = leg(prod, p); assert!(l != 0); l }
fn core_y8(pr: &[u32; 60]) -> u64 {
    let mut m8 = 1u64; for &q in pr { m8 = m8 * (q as u64 % 8) % 8; }
    let mut f8 = 0u64; for i in 0..60 { let mut t = 1u64; for j in 0..60 { if j != i { t = t * (pr[j] as u64 % 8) % 8; } } f8 = (f8 + t) % 8; }
    let a8 = (f8 + 2 * m8) % 8; assert!(a8 % 2 == 1);
    let mut y8 = 0; let mut cnt = 0; for y in [1u64, 3, 5, 7] { if (y * a8 + m8) % 8 == 1 { y8 = y; cnt += 1; } } assert!(cnt == 1); y8 }
struct Plant { c: [i32; 60], y8: u64 }
fn core_data(ci: usize, cores: &Vec<[u32; 60]>, ov: &HashMap<usize, Plant>) -> ([i32; 60], u64) {
    if let Some(p) = ov.get(&ci) { return (p.c, p.y8); }
    let mut c = [0i32; 60]; for i in 1..60 { c[i] = core_c(&cores[ci], i); } (c, core_y8(&cores[ci])) }
fn core_key(cfg: &Cfg, pr: &[u32; 60], ov: Option<&Plant>) -> u64 {
    let mut k = 0u64;
    for (i, &p) in cfg.kp.iter().enumerate() { let j = pr.binary_search(&(p as u32)).unwrap(); let c = match ov { Some(o) => o.c[j], None => core_c(pr, j) }; if c == -1 { k |= 1 << i; } }
    let y8 = match ov { Some(o) => o.y8, None => core_y8(pr) }; k | ((y8 >> 1) << cfg.nk) }
struct Tabs { m: Vec<u32>, mg: Vec<u64>, ct: Vec<Vec<u8>>, gst: Vec<u32> }
fn tabs(cfg: &Cfg) -> Tabs {
    let (mut m, mut mg, mut ct, mut gst) = (vec![], vec![], vec![], vec![]);
    for g in cfg.groups.iter() { let mm: u64 = g.iter().map(|&i| cfg.kp[i]).product(); assert!(mm < (1 << 31));
        let mut tb = vec![0u8; mm as usize];
        for r in 0..mm { let mut k = 0u8; for (b, &i) in g.iter().enumerate() { let l = leg(r, cfg.kp[i]); if l == 0 { k |= 0x80; } else if l == -1 { k |= 1 << b; } } tb[r as usize] = k; }
        m.push(mm as u32); mg.push(u64::MAX / mm + 1); ct.push(tb); gst.push(g[0] as u32); }
    Tabs { m, mg, ct, gst } }
struct St { primes: u64, bithits: u64, keyhits: u64, surv: u64, found: Vec<bool> }
fn write_atomic(path: &str, s: &str) { let tmp = format!("{}.tmp", path); std::fs::write(&tmp, s).unwrap(); std::fs::rename(&tmp, path).unwrap(); }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    assert!(a.len() >= 4 && a[1] == "join", "usage: synj2 join CORES L [lo=] [out=] [ckpt=] [blk=] [plant=] [seed=] [plantout=] [brute=1] [rss=GB]");
    let opt = |k: &str| a.iter().skip(4).find_map(|s| s.strip_prefix(&format!("{}=", k)).map(|v| v.to_string()));
    for s in a.iter().skip(4) { let k = s.split('=').next().unwrap(); assert!(["lo","out","ckpt","blk","plant","seed","plantout","brute","rss","dumpc"].contains(&k) && s.contains('='), "unknown option {}", s); }
    let cfg = cfg_from_env(); let lim: u64 = a[3].parse::<f64>().unwrap() as u64; assert!(lim >= 1000);
    let rss_gb: f64 = opt("rss").map(|s| s.parse().unwrap()).unwrap_or(8.0);
    std::thread::spawn(move || loop { std::thread::sleep(std::time::Duration::from_millis(300)); let (_, mx) = rus();
        if mx > rss_gb { eprintln!("synj2 WATCHDOG: peak RSS {:.2} GB > limit {} GB; abort (checkpoint intact)", mx, rss_gb); std::process::exit(86); } });
    let t0 = std::time::Instant::now(); let SEGB: u64 = 1u64 << seglog();
    let cores = load_cores(&a[2], &cfg);
    // dumpc=N (gate tool): print y8 and the 59 Legendre signs c_i of the first N cores, as computed by core_c / core_y8, then exit (independent GP check of the wide path)
    if let Some(n) = opt("dumpc") { let n: usize = n.parse().unwrap(); for ci in 0..n.min(cores.len()) { let (c, y8) = core_data(ci, &cores, &HashMap::new());
        println!("COREC {} {} {}", ci, y8, c[1..].iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")); } return; }
    let tb = tabs(&cfg);
    eprintln!("h {} key primes {} groups {} cores {} L {} load {:.1}s", cfg.h, cfg.nk, cfg.groups.len(), cores.len(), lim, t0.elapsed().as_secs_f64());
    let ylo: u64 = opt("lo").map(|s| s.parse::<f64>().unwrap() as u64).unwrap_or(0);
    // plants (same RNG sequence as the prototype for lo = 0)
    let nplant: usize = opt("plant").map(|s| s.parse().unwrap()).unwrap_or(0);
    let mut seed: u64 = opt("seed").map(|s| s.parse().unwrap()).unwrap_or(12345);
    let mut rnd = || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed };
    let mut plants: Vec<(usize, u64)> = vec![]; let mut ov: HashMap<usize, Plant> = HashMap::new();
    let ya = ylo.max(175) | 1;
    for _ in 0..nplant { let ci = (rnd() % cores.len() as u64) as usize; if plants.iter().any(|&(c, _)| c == ci) { continue; }
        let y0 = loop { let y = ya + 2 * (rnd() % ((lim - ya) / 2)); if is_prime(y) && !cores[ci].iter().any(|&p| p as u64 == y) { break y; } };
        let mut c = [0i32; 60]; for i in 1..60 { c[i] = leg(y0, cores[ci][i] as u64); } ov.insert(ci, Plant { c, y8: y0 % 8 }); plants.push((ci, y0)); }
    if let Some(f) = opt("plantout") { let mut w = std::fs::File::create(f).unwrap(); for &(c, y) in &plants { writeln!(w, "{} {}", c, y).unwrap(); } }
    let mut tg: Vec<(u64, u32)> = cores.iter().enumerate().map(|(i, c)| (core_key(&cfg, c, ov.get(&i)), i as u32)).collect();
    tg.sort_unstable(); let keys: Vec<u64> = tg.iter().map(|x| x.0).collect();
    let w = cfg.nk + 2; let nt = keys.len(); let lg = 64 - (nt as u64).leading_zeros() as usize;
    let bb_bits = (lg + 4).clamp(16, 27).min(w); let i0 = w - bb_bits;
        let gb = cfg.groups.iter().position(|g| g.contains(&i0.min(cfg.nk - 1))).unwrap();
    let mut bits = vec![0u64; 1usize << (bb_bits.saturating_sub(6)).max(1)];
    for &k in &keys { let b = (k >> i0) as usize; bits[b >> 6] |= 1 << (b & 63); }
    let ng = cfg.groups.len();
    let mut hs = 0xcbf29ce484222325u64; for &x in &[cfg.h, lim, ylo, nt as u64, i0 as u64] { fnv(&mut hs, x); } for &k in &keys { fnv(&mut hs, k); }
    eprintln!("setup {:.1}s targets {} bitmap bits 2^{} first group {} hash {:016x} RSS peak {:.2} GB", t0.elapsed().as_secs_f64(), nt, bb_bits, gb, hs, rus().1);
    let sp = small_primes(((lim as f64).sqrt() as u64) + 2); let sp: Vec<u32> = sp.iter().skip(6).map(|&p| p as u32).collect(); // 2 and 3,5,7,11,13 are handled by the periodic pattern below
    const PER: usize = 15015; let mut pw = vec![0u64; PER];
    for i in 0..PER { let mut wd = 0u64; for b in 0..64usize { let jj = (i + b) as u64; if [3u64,5,7,11,13].iter().any(|&p| jj % p == (p - 1) / 2) { wd |= 1 << b; } } pw[i] = wd; }
    let blk: u64 = opt("blk").map(|s| s.parse::<f64>().unwrap() as u64).unwrap_or((1u64 << 32)); let step = 2 * SEGB; assert!(blk >= step);
    let blk = blk / step * step;
    // checkpoint / output
    let outp = opt("out"); let ckp = opt("ckpt"); assert!(ckp.is_none() || outp.is_some(), "ckpt requires out");
    let mut st = St { primes: 0, bithits: 0, keyhits: 0, surv: 0, found: vec![false; plants.len()] };
    let mut base0 = ylo & !1u64; let mut base = base0;
    let mut outf: Option<std::fs::File> = None; let mut outbuf: Vec<u8> = vec![];
    if let Some(o) = &outp { let part = format!("{}.part", o);
        let mut resumed = false;
        if let Some(ck) = &ckp { if let Ok(txt) = std::fs::read_to_string(ck) { let kv: HashMap<&str, &str> = txt.split_whitespace().filter_map(|t| t.split_once('=')).collect();
            let g = |k: &str| kv.get(k).unwrap_or_else(|| panic!("ckpt {}: missing {}", ck, k)).to_string();
            assert!(g("hash") == format!("{:016x}", hs) && g("blk") == blk.to_string() && g("base0") == base0.to_string(), "CKPT MISMATCH: {} belongs to another run (hash/blk/lo); refusing to resume", ck);
            base = g("next").parse().unwrap(); st.primes = g("primes").parse().unwrap(); st.bithits = g("bithits").parse().unwrap(); st.keyhits = g("keyhits").parse().unwrap(); st.surv = g("surv").parse().unwrap();
            let fs = g("found"); assert!(fs.len() == plants.len()); st.found = fs.chars().map(|c| c == '1').collect();
            let olen: u64 = g("outlen").parse().unwrap(); let f = std::fs::OpenOptions::new().write(true).open(&part).unwrap_or_else(|e| panic!("resume: {} missing: {}", part, e));
            assert!(f.metadata().unwrap().len() >= olen, "resume: {} shorter than checkpoint", part); f.set_len(olen).unwrap(); resumed = true;
            eprintln!("RESUME at {} primes so far {}", base, st.primes); } }
        let mut f = if resumed { std::fs::OpenOptions::new().write(true).open(&part).unwrap() } else { std::fs::File::create(&part).unwrap() };
        f.seek(SeekFrom::End(0)).unwrap(); outf = Some(f); }
    let to_file = outf.is_some(); let emit = |s: String, outbuf: &mut Vec<u8>| { if to_file { outbuf.extend_from_slice(s.as_bytes()); } else { print!("{}", s); } };
    let mut seg = vec![0u64; (SEGB / 64) as usize]; let mut nxt = vec![0u32; sp.len()];
    let (mut cand, mut ky, mut bbv, mut bad): (Vec<u32>, Vec<u64>, Vec<u32>, Vec<u8>) = (vec![], vec![0; CH], vec![0; CH], vec![0; CH]);
    let mut pass: Vec<usize> = vec![];
    let ru0 = rus().0; let np0 = st.primes;
    while base < lim {
        let bend = base + blk;
        // (re)initialise next offsets at the start of the block (division, once per block)
        for (i, &p) in sp.iter().enumerate() { let p = p as u64; let mut m = ((base + 1 + p - 1) / p) * p; if m < p * p { m = p * p; } if m % 2 == 0 { m += p; }
            // a prime whose first needed multiple (p^2 or later) lies beyond this block has no hit in it: clamp to a value no segment of the block can reach (the block has at most 2^31 bits; each segment subtracts SEGB), instead of overflowing u32 (191, 2026-12-29: Bs_00 asserted here at base 0 with p > 65536)
            let j = ((m - base - 1) / 2).min((1u64 << 31) + SEGB - 1); nxt[i] = j as u32; }
        let mut sbase = base; let mut chk = 0u64;
        while sbase < bend && sbase < lim {
            { let mut s = ((sbase / 2) % PER as u64) as usize; for w in seg.iter_mut() { *w = pw[s]; s += 64; if s >= PER { s -= PER; } } }
            for (i, &p) in sp.iter().enumerate() { let mut j = nxt[i]; if mutant() == 1 && p == 1009 { j = SEGB as u32; }
                while (j as u64) < SEGB { seg[(j >> 6) as usize] |= 1 << (j & 63); j += p; }
                nxt[i] = if mutant() == 4 && p == 17 { j } else { j - SEGB as u32 }; }
            // collect candidate offsets
            cand.clear();
            for (wi, &wd) in seg.iter().enumerate() { let mut f = !wd; while f != 0 { let b = f.trailing_zeros() as u64; f &= f - 1; let j = wi as u64 * 64 + b; let y = sbase + 1 + 2 * j;
                if y > lim { break; } if y < 175 || y < ylo { continue; } cand.push(j as u32); } }
            // self-check: every 61st candidate must be prime (loud stop), contiguity of segments
            { let mut t = 0; while t < cand.len() { let y = sbase + 1 + 2 * cand[t] as u64; assert!(is_prime(y), "SIEVE INCONSISTENCY: {} flagged prime but is composite (segment base {})", y, sbase); t += 61; } }
            st.primes += cand.len() as u64; chk += 1;
            let bm: Vec<u32> = (0..ng).map(|g| (sbase % tb.m[g] as u64) as u32).collect();
            let mut c0 = 0;
            while c0 < cand.len() { let n = (cand.len() - c0).min(CH);
                // stage 1: key bits of the groups gb..ng-1 and the class, batch
                for t in 0..n { let j = cand[c0 + t] as u64; let off = (1 + 2 * j) as u32; let y = sbase + 1 + 2 * j;
                    let cls = if mutant() == 2 { (y & 3) >> 1 } else { (y & 7) >> 1 };
                    let mut k = cls << cfg.nk; let mut bd = 0u8;
                    for g in (gb..ng).rev() { if mutant() == 5 && g == ng - 1 { continue; } let c = unsafe { *tb.ct.get_unchecked(g).get_unchecked(fm(bm[g] + off, tb.m[g], tb.mg[g]) as usize) }; bd |= c; k |= ((c & 0x7f) as u64) << tb.gst[g]; }
                    ky[t] = k; bbv[t] = (k >> (i0 + (mutant() == 3) as usize)) as u32; bad[t] = bd & 0x80; }
                // stage 2: independent probes of the target bitmap
                pass.clear();
                for t in 0..n { let b = bbv[t] as usize; let hit = (bits[b >> 6] >> (b & 63)) & 1; if hit == 1 && bad[t] == 0 { pass.push(t); } }
                // stage 3: remaining groups, full key, binary search, exact tests
                for &t in &pass { st.bithits += 1; let j = cand[c0 + t] as u64; let off = (1 + 2 * j) as u32; let y = sbase + 1 + 2 * j; let mut k = ky[t]; let mut bd = 0u8;
                    for g in 0..gb { let c = unsafe { *tb.ct.get_unchecked(g).get_unchecked(fm(bm[g] + off, tb.m[g], tb.mg[g]) as usize) }; bd |= c; k |= ((c & 0x7f) as u64) << tb.gst[g]; }
                    if bd & 0x80 != 0 { continue; }
                    let mut lo = keys.partition_point(|&x| x < k);
                    while lo < keys.len() && keys[lo] == k { st.keyhits += 1; let ci = tg[lo].1 as usize; lo += 1;
                        if cores[ci].iter().any(|&p| p as u64 == y) { continue; }
                        let (c, _) = core_data(ci, &cores, &ov);
                        if (1..60).all(|i| cfg.kp.contains(&(cores[ci][i] as u64)) || leg(y, cores[ci][i] as u64) == c[i]) { st.surv += 1;
                            // full verification of a hit: prime, mod 8, every odd prime (loud stop on disagreement)
                            let (c, y8) = core_data(ci, &cores, &ov);
                            assert!(is_prime(y) && y % 8 == y8 && (1..60).all(|i| leg(y, cores[ci][i] as u64) == c[i]), "HIT FAILS FULL RE-VERIFICATION core {} y {}", ci, y);
                            match plants.iter().position(|&(pc, yy)| pc == ci && yy == y) { Some(q) => { st.found[q] = true; emit(format!("PLANTFOUND core {} y {}\n", ci, y), &mut outbuf); } None => emit(format!("SURV core {} y {}\n", ci, y), &mut outbuf) } } }
                }
                c0 += n; }
            sbase += step; if mutant() == 6 && sbase == base + 3 * step { sbase += step; } }
        base = sbase; let _ = chk;
        // block done: flush output, write checkpoint atomically
        if let (Some(f), Some(ck)) = (outf.as_mut(), ckp.as_ref()) { f.write_all(&outbuf).unwrap(); outbuf.clear(); f.sync_all().unwrap();
            let olen = f.metadata().unwrap().len();
            let fs: String = st.found.iter().map(|&b| if b { '1' } else { '0' }).collect();
            write_atomic(ck, &format!("synj2ckpt v1 hash={:016x} blk={} base0={} next={} outlen={} primes={} bithits={} keyhits={} surv={} found={}\n", hs, blk, base0, base, olen, st.primes, st.bithits, st.keyhits, st.surv, fs));
            eprintln!("ckpt next {} primes {} ({:.0}s)", base, st.primes, t0.elapsed().as_secs_f64()); }
        else if let Some(f) = outf.as_mut() { f.write_all(&outbuf).unwrap(); outbuf.clear(); }
    }
    let _ = &mut base0;
    let nf = st.found.iter().filter(|&&x| x).count();
    emit(format!("DONE H {} LO {} L {} cores {} primes {} survivors {} plants {} found {} {}\n", cfg.h, ylo, lim, cores.len(), st.primes, st.surv, plants.len(), nf, if nf == plants.len() { "PLANTS-OK" } else { "PLANTS-FAIL" }), &mut outbuf);
    if let (Some(f), Some(o)) = (outf.as_mut(), outp.as_ref()) { f.write_all(&outbuf).unwrap(); f.sync_all().unwrap(); std::fs::rename(format!("{}.part", o), o).unwrap(); }
    let (u, mx) = rus(); let dp = (st.primes - np0).max(1) as f64;
    eprintln!("STATS primes {} bithits {} keyhits {} user {:.1}s total, join {:.1}s => {:.1} ns/prime, peak RSS {:.2} GB", st.primes, st.bithits, st.keyhits, u, u - ru0, (u - ru0) * 1e9 / dp, mx);
    if opt("brute").is_some() { // independent reference: every prime y, exact conditions, all cores (small L only)
        assert!(lim <= 100_000_000, "brute needs L <= 1e8"); let pl = small_primes(lim); let mut nb = 0;
        for ci in 0..cores.len() { let (c, y8) = core_data(ci, &cores, &ov);
            for &y in pl.iter().filter(|&&y| y >= ya.max(175)) { if y % 8 != y8 || cores[ci].iter().any(|&p| p as u64 == y) { continue; }
                if (1..60).all(|i| leg(y, cores[ci][i] as u64) == c[i]) { println!("BRUTE core {} y {}", ci, y); nb += 1; } } }
        eprintln!("brute survivors {}", nb); }
}
