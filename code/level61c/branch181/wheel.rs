// wheel_fast.rs : same search and same output lines as wheel.rs (tails 1 <= y <= L of a core), by a bit sieve.
// Conditions (unchanged, exact): (8) y = y8 (mod 8); (p) (y|p) = c_p for every odd p | M.
// Method: the conditions at 8, 3, ..., 23 give 142,560 classes f modulo M1 = 8*3*5*...*23 = 892,371,480 (CRT).
// In a class, y = f + k*M1, 0 <= k <= (L - f)/M1.  For a prime p not dividing M1, y = a (k - k0) (mod p) with
// a = M1 mod p, k0 = -f/a mod p, so (y|p) = (a|p)(k - k0|p): the admissible k form a fixed pattern of period p,
// shifted by k0.  The patterns of all shifts are tabulated as bit rows; a class is the AND of one row per prime.
// Primes 29..43 -> "cand", 47, 53 -> "p1", 59, 61 -> "p2" (same counters as wheel.rs), then 67, 71, 73 by rows as well,
// then every remaining k is tested at the remaining primes of M by a residue table (exact Legendre symbol).
// No y is dropped except by a failed condition (8) or (p); counts cand / p1 / p2 / surv are those of wheel.rs.
//
// build: rustc -C opt-level=3 -C target-cpu=native wheel_fast.rs -o wheel_fast
// run  : wheel_fast run   FILE L NTHREADS [SKIPGROUPS [ONLY [GEND]]]     (as wheel.rs)
//        wheel_fast check FILE CORE L        (class sieve versus a direct loop over y = y8 mod 8, all 59 odd primes)
//        wheel_fast plant FILE L N           (N planted tails y0 <= L on real cores carrying the signs of y0)
//        branch prime: environment variables BRANCH_H and CORE_N = 60, no default (branch181: strict core loader, 2026-12-25)
include!("common.rs");
/// branch prime h (the smallest prime missing from U): environment variable BRANCH_H, NO default (branch181 pipeline: set by hconf.sh)
/// and CORE_N = 60 (primes per core, |U| = 61): this program is for |U| = 61 only.
fn branch_h() -> u64 {
    let h: u64 = std::env::var("BRANCH_H").expect("BRANCH_H not set (source hconf.sh)").parse().expect("BRANCH_H");
    let cn: usize = std::env::var("CORE_N").expect("CORE_N not set (source hconf.sh)").parse().expect("CORE_N");
    assert!(cn == 60, "CORE_N = {} but this program is for cores of 60 primes (|U| = 61)", cn);
    let isp = |n: u64| n >= 2 && (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0);
    assert!(isp(h) && h > 61 && h < 3000);
    h
}
/// load_cores of common.rs for any branch.  STRICT (branch181): EVERY non-empty line must be a core of exactly 60 primes, ascending, distinct,
/// containing the prime before h and not h; anything else (mixed sizes, a file of another branch, an empty file) stops the program loudly.
fn load_cores_h(path: &str, h: u64) -> Vec<Core> {
    let isp = |n: u64| n >= 2 && (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0);
    let prev = (2..h).rev().find(|&n| isp(n)).unwrap();
    let txt = fs::read_to_string(path).expect("read cores");
    let mut out = Vec::new();
    for (ln, line) in txt.lines().enumerate() {
        let t = line.trim().trim_start_matches('[').trim_end_matches(']');
        if t.is_empty() {
            continue;
        }
        let pr: Vec<u64> = t.split(',').map(|s| s.trim().parse::<u64>().unwrap_or_else(|_| panic!("{} line {}: not a number", path, ln + 1))).collect();
        assert!(pr.len() == 60, "{} line {}: {} primes, expected 60 (MIXED OR WRONG-SIZE INPUT): {}", path, ln + 1, pr.len(), line);
        assert!(pr.windows(2).all(|w| w[0] < w[1]), "{} line {}: primes not strictly ascending", path, ln + 1);
        assert!(pr.contains(&prev) && !pr.contains(&h), "{} line {}: core of another branch (needs {} and not {})", path, ln + 1, prev, h);
        let id = out.len();
        out.push(mk_core(id, pr));
    }
    assert!(!out.is_empty(), "{}: no cores", path);
    out
}
use std::convert::TryInto;
use std::env;
use std::time::Instant;

const M1P: [u64; 8] = [3, 5, 7, 11, 13, 17, 19, 23];
const M2P: [u64; 5] = [29, 31, 37, 41, 43]; // defines the 32 pattern groups, as in wheel.rs
const SIEVE: [u64; 12] = [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73];
const I_CAND: usize = 4; // after SIEVE[4] = 43
const I_P1: usize = 6; // after 53
const I_P2: usize = 8; // after 61

fn idem(m: u64, q: u64) -> u64 {
    let c = m / q;
    let mut inv = 0;
    for t in 1..q {
        if (c % q) * t % q == 1 {
            inv = t;
            break;
        }
    }
    assert!(inv != 0);
    ((c as u128 * inv as u128) % m as u128) as u64
}
fn cidx(core: &Core, p: u64) -> usize {
    core.pr.iter().position(|&q| q == p).expect("prime missing from core")
}
fn pattern(core: &Core) -> usize {
    let mut pat = 0;
    for (j, &p) in M2P.iter().enumerate() {
        if core.c[cidx(core, p)] == 1 {
            pat |= 1 << j;
        }
    }
    pat
}
#[derive(Default, Clone, Copy)]
struct Stats {
    cand: u64,
    p1: u64,
    p2: u64,
    surv: u64,
}
struct Tab {
    m1: u64,
    e8: u64,
    e1: Vec<u64>,
    nw: usize,
    kmax: u64,              // largest k with k*M1 <= L
    rows: Vec<Vec<u64>>,    // rows[i][(s*p + k0)*nw ..][..nw], s = 0 for sign -1, 1 for +1
    kz: Vec<Vec<u16>>,      // kz[i][f mod p] = k0
    qr: Vec<Vec<i8>>,       // qr[p][r] = Legendre symbol (r|p), p prime < 65536 on demand
}
fn mk_tab(lim: u64) -> Tab {
    let mut m1 = 8u64;
    for &p in &M1P {
        m1 *= p;
    }
    let kmax = lim / m1;
    let nw = (kmax as usize + 1 + 63) / 64;
    let mut rows = vec![];
    let mut kz = vec![];
    for &p in &SIEVE {
        let a = m1 % p;
        let la = leg(a, p);
        let lt: Vec<i32> = (0..p).map(|d| leg(d, p)).collect();
        let ainv = inv_mod_prime(a, p);
        let mut r = vec![0u64; (2 * p as usize) * nw];
        for s in 0..2usize {
            let want = if s == 1 { 1 } else { -1 };
            for k0 in 0..p {
                let base = (s * p as usize + k0 as usize) * nw;
                for k in 0..=kmax {
                    let d = (k + p - k0 % p) % p; // k - k0 mod p
                    if la * lt[d as usize] == want {
                        r[base + (k / 64) as usize] |= 1u64 << (k % 64);
                    }
                }
            }
        }
        rows.push(r);
        // k0 = -f / a mod p
        kz.push((0..p).map(|fr| ((p - fr) % p * ainv % p) as u16).collect());
    }
    Tab { m1, e8: idem(m1, 8), e1: M1P.iter().map(|&p| idem(m1, p)).collect(), nw, kmax, rows, kz, qr: vec![] }
}
fn qr_table(p: u64) -> Vec<i8> {
    let mut t = vec![-1i8; p as usize];
    t[0] = 0;
    for x in 1..p {
        t[(x * x % p) as usize] = 1;
    }
    t
}
/// classes f modulo M1 of the conditions at 8 and at 3..23
fn flist(t: &Tab, core: &Core) -> Vec<u64> {
    let mut l = vec![((core.y8 as u128 * t.e8 as u128) % t.m1 as u128) as u64];
    for (j, &p) in M1P.iter().enumerate() {
        let sign = core.c[cidx(core, p)];
        let cls: Vec<u64> = (1..p).filter(|&r| leg(r, p) == sign).collect();
        assert!(cls.len() as u64 == (p - 1) / 2);
        let mut out = Vec::with_capacity(l.len() * cls.len());
        for &x in &l {
            for &r in &cls {
                out.push((x + r * t.e1[j]) % t.m1); // < 2^30 + 23 * 2^30
            }
        }
        l = out;
    }
    l
}
struct CoreTab {
    srow: Vec<usize>,          // per sieve prime: offset of the rows of the core's sign (usize::MAX: prime not in M)
    rest: Vec<(u64, Vec<u8>, i8)>, // remaining odd primes of M: ok[r] = ((r|p) == c_p); empty table (p >= 65536, branch 173): Legendre symbol computed directly
}
fn mk_coretab(t: &Tab, core: &Core) -> CoreTab {
    let mut srow = vec![];
    for (i, &p) in SIEVE.iter().enumerate() {
        let _ = i;
        match core.pr.iter().position(|&q| q == p) {
            Some(ix) => srow.push((if core.c[ix] == 1 { p as usize } else { 0 }) * t.nw),
            None => srow.push(usize::MAX),
        }
    }
    // counters cand / p1 / p2 need the primes up to 61 in M (true for every core of a branch h > 61)
    assert!(srow[..=I_P2].iter().all(|&x| x != usize::MAX));
    let mut rest = vec![];
    for (ix, &p) in core.pr.iter().enumerate() {
        if p == 2 || M1P.contains(&p) || SIEVE.contains(&p) {
            continue;
        }
        let c = core.c[ix] as i8;
        if p < 65536 { rest.push((p, t.qr[p as usize].iter().map(|&x| (x == c) as u8).collect(), c)); } else { rest.push((p, vec![], c)); }
    }
    CoreTab { srow, rest }
}
#[inline(always)]
fn and_rows(w: &mut [u64], r: &[u64]) {
    let n = w.len().min(r.len());
    let (w, r) = (&mut w[..n], &r[..n]);
    let mut i = 0;
    while i + 4 <= n {
        let a: &mut [u64; 4] = (&mut w[i..i + 4]).try_into().unwrap();
        let b: &[u64; 4] = (&r[i..i + 4]).try_into().unwrap();
        a[0] &= b[0];
        a[1] &= b[1];
        a[2] &= b[2];
        a[3] &= b[3];
        i += 4;
    }
    while i < n {
        w[i] &= r[i];
        i += 1;
    }
}
#[inline(always)]
fn popc(w: &[u64]) -> u64 {
    w.iter().map(|x| x.count_ones() as u64).sum()
}
/// All 1 <= y <= lim with every condition; counters as in wheel.rs.  keep: the y that pass the primes <= 43.
fn sieve_core(t: &Tab, core: &Core, lim: u64, st: &mut Stats, surv: &mut Vec<u64>, mut keep: Option<&mut Vec<u64>>) {
    let fl = flist(t, core);
    let ct = mk_coretab(t, core);
    let nw = t.nw;
    let mut w = vec![0u64; nw];
    for &f in &fl {
        if f > lim || f == 0 {
            continue; // f = 0 cannot occur (y8 is odd); y >= 1 always
        }
        let km = (lim - f) / t.m1; // k = 0..=km
        debug_assert!(km <= t.kmax);
        let full = (km / 64) as usize;
        for x in w[..full].iter_mut() {
            *x = !0;
        }
        w[full] = if km % 64 == 63 { !0 } else { (1u64 << (km % 64 + 1)) - 1 };
        for x in w[full + 1..].iter_mut() {
            *x = 0;
        }
        let f32 = f as u32;
        let mut alive = true;
        for i in 0..SIEVE.len() {
            if ct.srow[i] != usize::MAX {
                let p = SIEVE[i] as u32;
                let k0 = t.kz[i][(f32 % p) as usize] as usize;
                let o = ct.srow[i] + k0 * nw;
                let r = &t.rows[i][o..o + nw];
                and_rows(&mut w, r);
                let any = if i >= I_P2 { w.iter().fold(0u64, |a, &x| a | x) } else { 1 };
                if i == I_CAND {
                    st.cand += popc(&w);
                    if let Some(kp) = keep.as_deref_mut() {
                        for (wi, &x) in w.iter().enumerate() {
                            let mut b = x;
                            while b != 0 {
                                kp.push(f + (wi as u64 * 64 + b.trailing_zeros() as u64) * t.m1);
                                b &= b - 1;
                            }
                        }
                    }
                } else if i == I_P1 {
                    st.p1 += popc(&w);
                } else if i == I_P2 {
                    st.p2 += popc(&w);
                }
                if any == 0 && i >= I_P2 {
                    alive = false;
                    break;
                }
            }
        }
        if !alive {
            continue;
        }
        for (wi, &x) in w.iter().enumerate() {
            let mut b = x;
            'bit: while b != 0 {
                let y = f + (wi as u64 * 64 + b.trailing_zeros() as u64) * t.m1;
                b &= b - 1;
                for (p, ok, c) in &ct.rest {
                    if ok.is_empty() { if leg(y % p, *p) as i8 != *c { continue 'bit; } } else if ok[(y % p) as usize] == 0 {
                        continue 'bit;
                    }
                }
                st.surv += 1;
                surv.push(y);
            }
        }
    }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let mode = a[1].as_str();
    let cores = load_cores_h(&a[2], branch_h());
    let lim: u64 = if mode == "check" { a[4].parse::<f64>().unwrap() as u64 } else { a[3].parse::<f64>().unwrap() as u64 };
    let mut t = mk_tab(lim);
    let pmax = cores.iter().map(|c| *c.pr.last().unwrap()).max().unwrap();
    t.qr = (0..=pmax.min(65535)).map(|p| if cores.iter().any(|c| c.pr.contains(&p)) && p > 2 { qr_table(p) } else { vec![] }).collect();
    eprintln!("cores (h={}) loaded: {}   M1 = {}  words/class {}", branch_h(), cores.len(), t.m1, t.nw);
    if mode == "check" {
        let ci: usize = a[3].parse().unwrap();
        let core = &cores[ci];
        let mut st = Stats::default();
        let mut surv = vec![];
        let mut cand = vec![];
        sieve_core(&t, core, lim, &mut st, &mut surv, Some(&mut cand));
        cand.sort_unstable();
        surv.sort_unstable();
        // direct loop, independent of the classes and of the rows: Legendre symbols by modular exponentiation
        let small: Vec<(u64, i32)> = M1P.iter().chain(M2P.iter()).map(|&p| (p, core.c[cidx(core, p)])).collect();
        let (mut direct, mut dsurv) = (vec![], vec![]);
        let (mut dp1, mut dp2) = (0u64, 0u64);
        let mut y = core.y8;
        while y <= lim {
            if small.iter().all(|&(p, c)| leg(y, p) == c) {
                direct.push(y);
                let c1 = [47u64, 53].iter().all(|&p| leg(y, p) == core.c[cidx(core, p)]);
                let c2 = [59u64, 61].iter().all(|&p| leg(y, p) == core.c[cidx(core, p)]);
                dp1 += c1 as u64;
                dp2 += (c1 && c2) as u64;
                if core.pr.iter().zip(core.c.iter()).skip(1).all(|(&p, &c)| leg(y, p) == c) {
                    dsurv.push(y);
                }
            }
            y += 8;
        }
        let s1: u128 = cand.iter().map(|&x| x as u128).sum();
        let s2: u128 = direct.iter().map(|&x| x as u128).sum();
        println!(
            "check core {} y8 {} lim {} : sieve {} (sum {})  direct {} (sum {})  equal {}  | chain: p1 {} p2 {} surv {} | direct p1 {} p2 {} surv {}  counters equal {}",
            ci, core.y8, lim, cand.len(), s1, direct.len(), s2, cand == direct, st.p1, st.p2, st.surv, dp1, dp2, dsurv.len(),
            st.cand == direct.len() as u64 && st.p1 == dp1 && st.p2 == dp2 && surv == dsurv
        );
        return;
    }
    if mode == "plant" {
        // wheel_fast plant FILE L N : N planted tails.  A real core gets the signs of a random y0 <= L (coprime to M),
        // so y0 satisfies every condition; the sieve must return it, and everything it returns must satisfy the
        // conditions by direct Legendre symbols.
        let n: usize = a[4].parse().unwrap();
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut rnd = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let (mut found, mut extra, mut bad) = (0usize, 0usize, 0usize);
        for k in 0..n {
            let base = &cores[(rnd() % cores.len() as u64) as usize];
            // one third of the plants within 2^31 of L, to exercise the upper bound y <= L
            let y0 = loop {
                let y = (if k % 3 == 0 { lim - rnd() % (1u64 << 31).min(lim / 2) } else { 1 + rnd() % lim }) | 1;
                if y <= lim && base.pr.iter().skip(1).all(|&p| y % p != 0) {
                    break y;
                }
            };
            let c: Vec<i32> = base.pr.iter().map(|&p| if p == 2 { 0 } else { leg(y0, p) }).collect();
            let core = Core { id: base.id, pr: base.pr.clone(), c, y8: y0 % 8 };
            let mut st = Stats::default();
            let mut surv = vec![];
            sieve_core(&t, &core, lim, &mut st, &mut surv, None);
            if surv.contains(&y0) {
                found += 1;
            }
            extra += surv.len() - surv.contains(&y0) as usize;
            for &y in &surv {
                if y == 0 || y > lim || y % 8 != core.y8 || !core.pr.iter().zip(core.c.iter()).skip(1).all(|(&p, &s)| leg(y, p) == s) {
                    bad += 1;
                }
            }
        }
        println!("PLANT L {} planted {} found {} other survivors {} invalid survivors {}  {}", lim, n, found, extra, bad, if found == n && bad == 0 { "PASS" } else { "FAIL" });
        return;
    }
    let nt: usize = a[4].parse().unwrap();
    let skip: usize = if a.len() > 5 { a[5].parse().unwrap() } else { 0 };
    let only: usize = if a.len() > 6 { a[6].parse().unwrap() } else { usize::MAX };
    let gend: usize = if a.len() > 7 { a[7].parse().unwrap() } else { 32 };
    let mut groups: Vec<Vec<&Core>> = (0..32).map(|_| vec![]).collect();
    for c in &cores {
        groups[pattern(c)].push(c);
    }
    let t0 = Instant::now();
    let mut tot = Stats::default();
    let mut ncore = 0usize;
    for (gi, grp) in groups.iter().enumerate() {
        if gi < skip || gi >= gend {
            continue;
        }
        let take = grp.len().min(only);
        let grp = &grp[..take];
        let res: Vec<(Stats, Vec<(usize, u64)>)> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..nt)
                .map(|th| {
                    let t = &t;
                    s.spawn(move || {
                        let mut st = Stats::default();
                        let mut found = vec![];
                        for (k, core) in grp.iter().enumerate() {
                            if k % nt != th {
                                continue;
                            }
                            let mut sv = vec![];
                            sieve_core(t, core, lim, &mut st, &mut sv, None);
                            for y in sv {
                                found.push((core.id, y));
                            }
                        }
                        (st, found)
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut gs = Stats::default();
        for (st, found) in res {
            gs.cand += st.cand;
            gs.p1 += st.p1;
            gs.p2 += st.p2;
            gs.surv += st.surv;
            for (id, y) in found {
                println!("SURVIVOR core {} y {} primes {:?}", id, y, cores[id].pr);
            }
        }
        tot.cand += gs.cand;
        tot.p1 += gs.p1;
        tot.p2 += gs.p2;
        tot.surv += gs.surv;
        ncore += grp.len();
        println!("GROUP {} cores {} cand {} p1 {} p2 {} surv {} elapsed {:.1}s", gi, grp.len(), gs.cand, gs.p1, gs.p2, gs.surv, t0.elapsed().as_secs_f64());
        std::io::Write::flush(&mut std::io::stdout()).unwrap();
    }
    println!("DONE L {} cores {} cand {} p1 {} p2 {} survivors {} elapsed {:.1}s (skip {})", lim, ncore, tot.cand, tot.p1, tot.p2, tot.surv, t0.elapsed().as_secs_f64(), skip);
}
