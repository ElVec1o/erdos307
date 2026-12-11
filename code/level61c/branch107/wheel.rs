// wheel.rs : small-tail search for the branch "107 not in U" at |U| = 61.
// For a core M (60 primes) and a tail y, N = M*y, the two squares are y*A + M and y*B + M with
// A = F(M)+2M, B = F(M)-2M. Necessary conditions used here (all exact, integer arithmetic only):
//   (8)  y = y8 (mod 8)                [y*A + M is an odd square, A odd, M even]
//   (p)  (y|p) = c_p = (M/p | p)       for every odd p | M   [y*A = s^2 (mod p), A = M/p (mod p), p does not divide s]
// The program lists EVERY integer 1 <= y <= L satisfying (8) and (p) for p <= 43 by a CRT join
// (m1 = 8*3*...*23, m2 = 29*...*43, m1*m2 > L), then tests the remaining 46 odd primes of M.
// Any y passing all 59 odd primes is printed as SURVIVOR (to be examined exactly in GP).
//
// build: rustc -C opt-level=3 -C target-cpu=native wheel.rs -o wheel
// run  : wheel run   FILE L NTHREADS [SKIPGROUPS]     (one log line per pattern group = checkpoint)
//        wheel check FILE CORE L                      (join versus direct loop, prints lists' checksum)
include!("common.rs");
use std::env;
use std::time::Instant;

const M1P: [u64; 8] = [3, 5, 7, 11, 13, 17, 19, 23];
const M2P: [u64; 5] = [29, 31, 37, 41, 43];

fn idem(m: u64, q: u64) -> u64 {
    // e = 1 mod q, 0 mod m/q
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

struct Wheel {
    m: u64,
    e8: u64,
    e1: Vec<u64>,
    e2: Vec<u64>,
}

fn mk_wheel() -> Wheel {
    let mut m: u64 = 8;
    for &p in M1P.iter().chain(M2P.iter()) {
        m = m.checked_mul(p).unwrap();
    }
    assert!(m < (1u64 << 62));
    Wheel { m, e8: idem(m, 8), e1: M1P.iter().map(|&p| idem(m, p)).collect(), e2: M2P.iter().map(|&p| idem(m, p)).collect() }
}

fn cidx(core: &Core, p: u64) -> usize {
    core.pr.iter().position(|&q| q == p).expect("prime missing from core")
}

fn extend(list: Vec<u64>, p: u64, sign: i32, e: u64, m: u64) -> Vec<u64> {
    let cls: Vec<u64> = (1..p).filter(|&r| leg(r, p) == sign).collect();
    assert!(cls.len() as u64 == (p - 1) / 2);
    let mut out = Vec::with_capacity(list.len() * cls.len());
    for &x in &list {
        for &r in &cls {
            out.push(((x as u128 + r as u128 * e as u128) % m as u128) as u64);
        }
    }
    out
}

fn glist(w: &Wheel, pat: usize) -> Vec<u64> {
    let mut l = vec![0u64];
    for (j, &p) in M2P.iter().enumerate() {
        let sign = if (pat >> j) & 1 == 1 { 1 } else { -1 };
        l = extend(l, p, sign, w.e2[j], w.m);
    }
    l.sort_unstable();
    l
}

fn flist(w: &Wheel, core: &Core) -> Vec<u64> {
    let mut l = vec![((core.y8 as u128 * w.e8 as u128) % w.m as u128) as u64];
    for (j, &p) in M1P.iter().enumerate() {
        l = extend(l, p, core.c[cidx(core, p)], w.e1[j], w.m);
    }
    l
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

struct Chain {
    t1: Vec<u8>, // index y mod 47*53
    t2: Vec<u8>, // index y mod 59*61
    rest: Vec<(u64, i32)>,
}

fn mk_chain(core: &Core) -> Chain {
    let c47 = core.c[cidx(core, 47)];
    let c53 = core.c[cidx(core, 53)];
    let c59 = core.c[cidx(core, 59)];
    let c61 = core.c[cidx(core, 61)];
    let t1 = (0..47u64 * 53).map(|r| (leg(r, 47) == c47 && leg(r, 53) == c53) as u8).collect();
    let t2 = (0..59u64 * 61).map(|r| (leg(r, 59) == c59 && leg(r, 61) == c61) as u8).collect();
    let rest = core.pr.iter().zip(core.c.iter()).filter(|(&p, _)| p > 61).map(|(&p, &c)| (p, c)).collect();
    Chain { t1, t2, rest }
}

#[inline(always)]
fn test(y: u64, ch: &Chain, st: &mut Stats, out: &mut Vec<u64>) {
    st.cand += 1;
    if ch.t1[(y % 2491) as usize] == 0 {
        return;
    }
    st.p1 += 1;
    if ch.t2[(y % 3599) as usize] == 0 {
        return;
    }
    st.p2 += 1;
    for &(p, c) in &ch.rest {
        if leg(y, p) != c {
            return;
        }
    }
    st.surv += 1;
    out.push(y);
}

/// All 1 <= y <= lim with the conditions at 8 and at the odd primes <= 43, fed to `test`.
/// If `keep` is given, the candidates themselves (before the chain) are stored there.
fn join(w: &Wheel, core: &Core, g: &[u64], lim: u64, st: &mut Stats, surv: &mut Vec<u64>, mut keep: Option<&mut Vec<u64>>) {
    let fl = flist(w, core);
    let ch = mk_chain(core);
    let m = w.m;
    assert!(lim < m);
    for &f in &fl {
        let lo = m - f;
        let hi = lo + lim;
        let mut i = g.partition_point(|&x| x < lo);
        while i < g.len() && g[i] <= hi {
            let y = f + g[i] - m;
            if y > 0 {
                if let Some(k) = keep.as_deref_mut() {
                    k.push(y);
                }
                test(y, &ch, st, surv);
            }
            i += 1;
        }
        if f <= lim {
            let hi2 = lim - f;
            let mut i = 0;
            while i < g.len() && g[i] <= hi2 {
                let y = f + g[i];
                if y > 0 {
                    if let Some(k) = keep.as_deref_mut() {
                        k.push(y);
                    }
                    test(y, &ch, st, surv);
                }
                i += 1;
            }
        }
    }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let mode = a[1].as_str();
    let cores = load_cores(&a[2]);
    let w = mk_wheel();
    eprintln!("cores (h=107) loaded: {}   m = {}", cores.len(), w.m);
    if mode == "check" {
        let ci: usize = a[3].parse().unwrap();
        let lim: u64 = a[4].parse::<f64>().unwrap() as u64;
        let core = &cores[ci];
        let g = glist(&w, pattern(core));
        let mut st = Stats::default();
        let mut surv = vec![];
        let mut cand = vec![];
        join(&w, core, &g, lim, &mut st, &mut surv, Some(&mut cand));
        cand.sort_unstable();
        // direct loop, independent of the CRT join
        let mut direct = vec![];
        let small: Vec<(u64, i32)> =
            M1P.iter().chain(M2P.iter()).map(|&p| (p, core.c[cidx(core, p)])).collect();
        let mut y = core.y8;
        while y <= lim {
            if small.iter().all(|&(p, c)| leg(y, p) == c) {
                direct.push(y);
            }
            y += 8;
        }
        let s1: u128 = cand.iter().map(|&x| x as u128).sum();
        let s2: u128 = direct.iter().map(|&x| x as u128).sum();
        println!(
            "check core {} y8 {} lim {} : join {} (sum {})  direct {} (sum {})  equal {}  | chain: p1 {} p2 {} surv {}",
            ci, core.y8, lim, cand.len(), s1, direct.len(), s2, cand == direct, st.p1, st.p2, st.surv
        );
        // the signs, for the GP cross-check
        let signs: Vec<String> = core.pr.iter().zip(core.c.iter()).skip(1).map(|(p, c)| format!("{}:{}", p, c)).collect();
        println!("signs {}", signs.join(" "));
        return;
    }
    // mode run
    let lim: u64 = a[3].parse::<f64>().unwrap() as u64;
    let nt: usize = a[4].parse().unwrap();
    let skip: usize = if a.len() > 5 { a[5].parse().unwrap() } else { 0 };
    let only: usize = if a.len() > 6 { a[6].parse().unwrap() } else { usize::MAX };
    let gend: usize = if a.len() > 7 { a[7].parse().unwrap() } else { 32 }; // groups [skip, gend); only = at most this many cores per group (sample)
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
        let g = glist(&w, gi);
        let take = grp.len().min(only);
        let grp = &grp[..take];
        let res: Vec<(Stats, Vec<(usize, u64)>)> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..nt)
                .map(|t| {
                    let g = &g;
                    let w = &w;
                    s.spawn(move || {
                        let mut st = Stats::default();
                        let mut found = vec![];
                        for (k, core) in grp.iter().enumerate() {
                            if k % nt != t {
                                continue;
                            }
                            let mut sv = vec![];
                            join(w, core, g, lim, &mut st, &mut sv, None);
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
        println!(
            "GROUP {} cores {} cand {} p1 {} p2 {} surv {} elapsed {:.1}s",
            gi, grp.len(), gs.cand, gs.p1, gs.p2, gs.surv, t0.elapsed().as_secs_f64()
        );
        std::io::Write::flush(&mut std::io::stdout()).unwrap();
    }
    println!(
        "DONE L {} cores {} cand {} p1 {} p2 {} survivors {} elapsed {:.1}s (skip {})",
        lim, ncore, tot.cand, tot.p1, tot.p2, tot.surv, t0.elapsed().as_secs_f64(), skip
    );
}
