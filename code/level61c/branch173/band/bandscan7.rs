// bandscan2.rs: bandscan with the exact path.  Lists all subsets Z of W with sigma(Z) in [xlo, xhi] (fixed point 2^100) by meet in the
// middle (W = S1 | S2 | V), and for every hit Z (P = Z u {u}, Q = (W\Z) u {y}):
//   eps = 1 - x x', rho = D'/D, u = (x'+rho)/eps, y = (x+1/rho)/eps   (floating point, approximate),
//   exact:  u = (N' D + D'^2)/Delta, y = (N D' + D^2)/Delta, Delta = D D' - N N' (D = prod Z, N = sum D/z, primed = complement).
// Screening: s = min(u, y).  tol = 1e-14 s + 1e-28/eps^2 (see note below).  tol >= 0.25: the hit is printed (NOFLOAT) for an exact check;
// otherwise a candidate c = round(s) with |s - c| < tol is tested EXACTLY modulo q = 2^61 - 1: c Delta = N' D + D'^2 (s = u) or
// c Delta = N D' + D^2 (s = y); a hit that passes is printed (SURV) and must be checked with big integers.  No other hit can be a solution.
// Tolerance: floating point error of s <= 3e-15 s relative on 40 real hits (calibrate with SAMP lines); fixed-point error of x (<= 59 2^-100) gives
// <= 1e-30/eps^2 absolute in y; both with a safety factor.
// Input (stdin): n p1..pn / n1 n2 / xlo xhi / r1 r2 sigma (r2 = 0: eps computed directly) / stride offset maxp / ln p_i (2^100) / sampmod
use std::io::Read;
const SC: u32 = 100;
#[cfg(pre)] const PS: u32 = 40;
const Q: u64 = (1u64 << 61) - 1;
fn mm(a: u64, b: u64) -> u64 { ((a as u128 * b as u128) % Q as u128) as u64 }
fn ad(a: u64, b: u64) -> u64 { let s = a + b; if s >= Q { s - Q } else { s } }
fn sb(a: u64, b: u64) -> u64 { if a >= b { a - b } else { a + Q - b } }
#[inline(always)] fn fcv(v: u128) -> f64 { let hi = (v >> 64) as u64; if hi == 0 { return (v as u64) as f64; } let sh = 64 - hi.leading_zeros(); let t = (v >> sh) as u64; let st = ((v & ((1u128 << sh) - 1)) != 0) as u64; ((t | st) as f64) * f64::from_bits(((1023 + sh) as u64) << 52) }
#[inline(always)] fn fci(v: i128) -> f64 { if v < 0 { -fcv(v.unsigned_abs()) } else { fcv(v as u128) } }
fn recip(p: u64) -> u128 { (1u128 << SC) / (p as u128) }
struct L { k: Vec<u128>, m: Vec<u64>, l: Vec<i128>, d: Vec<u64>, nn: Vec<u64>, dc: Vec<u64>, nc: Vec<u64>, pc: Vec<u8>, s8: Vec<u8> }
fn build(pr: &[u64], lnf: &[i128], shift: u32) -> L {
    let (mut k, mut m, mut l) = (vec![0u128], vec![0u64], vec![0i128]);
    let allp: u64 = pr.iter().fold(1u64, |a, &p| mm(a, p % Q));
    let alln: u64 = { let (mut d, mut n) = (1u64, 0u64); for &p in pr { n = ad(mm(n, p % Q), d); d = mm(d, p % Q); } n };
    let (mut d, mut nn, mut dc, mut nc) = (vec![1u64], vec![0u64], vec![allp], vec![alln]);
    // note: with p added, "not chosen" entries get complement (Dc p, Nc p + Dc) -- but the complement tables above are for the FULL set of this list;
    // we therefore build the complement of each subset directly at the end instead (below), and keep d, nn only here.
    for (i, &p) in pr.iter().enumerate() {
        let r = recip(p); let lp = lnf[i]; let n = k.len(); let pq = p % Q;
        let mut nk = Vec::with_capacity(2 * n); let mut nm = Vec::with_capacity(2 * n); let mut nl = Vec::with_capacity(2 * n);
        let mut nd = Vec::with_capacity(2 * n); let mut nnn = Vec::with_capacity(2 * n);
        let (mut a, mut b) = (0usize, 0usize);
        while a < n || b < n {
            let take_old = b == n || (a < n && k[a] <= k[b] + r);
            if take_old { nk.push(k[a]); nm.push(m[a]); nl.push(l[a]); nd.push(d[a]); nnn.push(nn[a]); a += 1; }
            else { nk.push(k[b] + r); nm.push(m[b] | (1u64 << (shift as usize + i))); nl.push(l[b] + lp); nd.push(mm(d[b], pq)); nnn.push(ad(mm(nn[b], pq), d[b])); b += 1; }
        }
        k = nk; m = nm; l = nl; d = nd; nn = nnn;
    }
    // complement within this list: mask m (global bit positions shift..shift+len-1) -> complement mask; compute D, N of the complement directly
    let len = pr.len(); dc.clear(); nc.clear();
    for idx in 0..k.len() {
        let (mut dd, mut nnx) = (1u64, 0u64);
        for i in 0..len { if (m[idx] >> (shift as usize + i)) & 1 == 0 { let pq = pr[i] % Q; nnx = ad(mm(nnx, pq), dd); dd = mm(dd, pq); } }
        dc.push(dd); nc.push(nnx);
    }
    let _ = (allp, alln);
    let (mut pc, mut s8) = (Vec::with_capacity(k.len()), Vec::with_capacity(k.len()));
    for idx in 0..k.len() { let (mut c, mut s) = (0u8, 0u64); for i in 0..len { if (m[idx] >> (shift as usize + i)) & 1 == 1 { c ^= 1; s += pr[i]; } } pc.push(c); s8.push((s & 7) as u8); }
    L { k, m, l, d, nn, dc, nc, pc, s8 }
}
fn getq(s1: &L, i: usize, s2: &L, j: usize, v: &L, bi: usize) -> (u64, u64, u64, u64) {
    let (d1, n1v, e1, f1) = (s1.d[i], s1.nn[i], s1.dc[i], s1.nc[i]);
    let (d2, n2v, e2, f2) = (s2.d[j], s2.nn[j], s2.dc[j], s2.nc[j]);
    let (d3, n3v, e3, f3) = (v.d[bi], v.nn[bi], v.dc[bi], v.nc[bi]);
    let dd = mm(mm(d1, d2), d3);
    let nn = ad(ad(mm(mm(n1v, d2), d3), mm(mm(d1, n2v), d3)), mm(mm(d1, d2), n3v));
    let dcc = mm(mm(e1, e2), e3);
    let ncc = ad(ad(mm(mm(f1, e2), e3), mm(mm(e1, f2), e3)), mm(mm(e1, e2), f3));
    (dd, nn, dcc, ncc)
}
// same side: both free primes on one side.  y_small = 2 xo / (eps + sqrt(eps^2 - 4 xo/rh)); returns (y_small, tol)
fn same_cand(eps: f64, xo: f64, rh: f64) -> (f64, f64) {
    let arg = eps * eps - 4.0 * xo / rh; let a = if arg > 0.0 { arg } else { 0.0 }; let sq = a.sqrt(); let ys = 2.0 * xo / (eps + sq);
    let tol = 1e-14 * ys + 1e-28 / (eps * eps) + if a > 0.0 { ys * 1e-13 * (4.0 * xo / rh) / (eps * sq * 2.0) } else { 1e30 };
    (ys, tol)
}
fn main() {
    let mut s = String::new(); std::io::stdin().read_to_string(&mut s).unwrap();
    let mut it = s.split_whitespace();
    let n: usize = it.next().unwrap().parse().unwrap();
    let w: Vec<u64> = (0..n).map(|_| it.next().unwrap().parse().unwrap()).collect();
    let n1: usize = it.next().unwrap().parse().unwrap(); let n2: usize = it.next().unwrap().parse().unwrap();
    let xlo: u128 = it.next().unwrap().parse().unwrap(); let xhi: u128 = it.next().unwrap().parse().unwrap();
    let r1: u128 = it.next().unwrap().parse().unwrap(); let r2: u128 = it.next().unwrap().parse().unwrap(); let sg: u128 = it.next().unwrap().parse().unwrap();
    let stride: usize = it.next().unwrap().parse().unwrap(); let off: usize = it.next().unwrap().parse().unwrap(); let maxp: usize = it.next().unwrap().parse().unwrap();
    let lnf: Vec<i128> = (0..n).map(|_| it.next().unwrap().parse().unwrap()).collect();
    let sampmod: u64 = it.next().unwrap().parse().unwrap();
    let tb0 = std::time::Instant::now(); let s1 = build(&w[..n1], &lnf[..n1], 0); let s2 = build(&w[n1..n1 + n2], &lnf[n1..n1 + n2], n1 as u32); let v = build(&w[n1 + n2..], &lnf[n1 + n2..], (n1 + n2) as u32);
    eprintln!("BUILD secs {:.3}", tb0.elapsed().as_secs_f64()); let ltot: i128 = lnf.iter().sum();
    let sc = (2f64).powi(SC as i32); let isc = 1.0 / sc; let sgf = sg as f64 / sc;
    let (n2l, lo, hi) = (s2.k.len(), xlo as i128, xhi as i128);
    let (mut hits, mut fpass, mut modq, mut nofloat, mut big, mut bcount, mut nonpos) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let (mut sfa, mut sfb, mut sna, mut snb, mut ssa, mut ssb) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    // bandscan5: 2-adic necessary conditions (prop:mod8(c), |U| odd, 2 in U) gate the exact tests; see gates/gateE.md
    let nofilter = std::env::var("NOFILTER").is_ok(); // plant regression: all flags true, behaves as bandscan4
    if !nofilter { assert!(n == 59 && w[0] == 2, "bandscan5: W must have 59 primes starting at 2"); }
    let n1w = if nofilter { 26 } else { w.iter().filter(|&&p| p % 4 == 1).count() };
    // tail classes mod 4 from prop:onemodfour: n1(W) + (#tails = 1 mod 4) = 2 mod 4
    let tcls: u8 = match n1w % 4 { 2 => 0 /* (3,3) */, 0 => 1 /* (1,1) */, 1 => 2 /* mixed (1,3) */, _ => { println!("FAMILY DEAD by prop:onemodfour (n1 = {})", n1w); return; } };
    let tcl_val: u64 = if tcls == 0 { 3 } else { 1 }; // class of both tails when equal
    let usum4: u64 = match tcls { 0 => 2, 1 => 2, _ => 0 }; // (u+y) mod 4
    let sw8: u64 = w.iter().sum::<u64>() & 7;
    let emax = ((r1 - xlo) as f64 / sc) * ((r2 - xlo) as f64 / sc) * 1.01;
    let lna = 3.9f64.ln() - 2.0 * emax.ln() - 0.01; // same-side A possible only if ln rho >= lna
    let lnb = 2.0 * emax.ln() - 3.5f64.ln() + 0.01; // same-side B possible only if ln rho <= lnb
    let (mut skipped, mut opp_ok_n, mut sa_ok_n, mut sb_ok_n) = (0u64, 0u64, 0u64, 0u64);
    let t0 = std::time::Instant::now(); let mut printed = 0usize;
    let c1: Vec<u8> = (0..s1.k.len()).map(|i| (((s1.m[i] & 1) as u8) << 4) | (s1.pc[i] << 3) | s1.s8[i]).collect();
    let cv: Vec<u8> = (0..v.k.len()).map(|i| (v.pc[i] << 3) | v.s8[i]).collect();
    let c2: Vec<u8> = (0..n2l).map(|j| (s2.pc[j] << 3) | s2.s8[j]).collect();
    #[cfg(pre)] let kp: Vec<u64> = s2.k.iter().map(|&k| (k >> PS) as u64).collect();
    // ---- sv1 per-prime filter (opposite sides): K stored primes (u8 residues), rest on demand from mask
    let pfk: usize = std::env::var("PFK").ok().map(|s| s.parse().unwrap()).unwrap_or(0); // number of odd primes of W used, 0 = off
    let odd: Vec<u64> = w.iter().cloned().filter(|&p| p > 2).collect();
    let pidx: Vec<usize> = odd.iter().map(|&p| w.iter().position(|&z| z == p).unwrap()).collect();
    let pinv = |a: u64, p: u64| -> u64 { let a = a % p; let (mut r, mut b, mut e) = (1u64, a, p - 2); while e > 0 { if e & 1 == 1 { r = r * b % p; } b = b * b % p; e >>= 1; } r };
    let tp: Vec<u64> = odd.iter().map(|&p| w.iter().filter(|&&z| z != p).fold(0, |s, &z| (s + pinv(z, p)) % p)).collect();
    let ivt: Vec<Vec<u64>> = odd.iter().map(|&p| w.iter().map(|&z| if z == p { 0 } else { pinv(z, p) }).collect()).collect();
    let ks = pfk.min(24); // stored primes (all <= 97 for this W)
    let mkres = |m: &Vec<u64>| -> Vec<u8> { let mut r = vec![0u8; m.len() * ks]; for (e, &mm_) in m.iter().enumerate() { for t in 0..ks { let p = odd[t]; let mut s = 0u64; let mut b = mm_; while b != 0 { let z = b.trailing_zeros() as usize; s += ivt[t][z]; b &= b - 1; } r[e * ks + t] = (s % p) as u8; } } r };
    let (rs1, rs2, rsv) = if pfk > 0 { (mkres(&s1.m), mkres(&s2.m), mkres(&v.m)) } else { (vec![], vec![], vec![]) };
    let pfpass = |i: usize, j: usize, b: usize, m: u64| -> bool {
        for t in 0..pfk { let p = odd[t]; let s = if t < ks { (rs1[i * ks + t] as u64 + rs2[j * ks + t] as u64 + rsv[b * ks + t] as u64) % p }
                          else { let mut s = 0u64; let mut bb = m; while bb != 0 { let z = bb.trailing_zeros() as usize; s += ivt[t][z]; bb &= bb - 1; } s % p };
            let inz = (m >> pidx[t]) & 1 == 1; if (inz && s == tp[t]) || (!inz && s == 0) { return false; } }
        true };
    let (mut pf_in, mut pf_out) = (0u64, 0u64);
    // ---- sv1 packed filter: 16 odd primes 3..59, folded residues r' = sum_{z in Z, z != p} 1/z - T_p [p in Z] (mod p); need r'(S1)+r'(S2)+r'(V) != 0
    let pv = !nofilter && std::env::var("PF7OFF").is_err(); let (mut sm_in, mut sm_out) = (0u64, 0u64); let nss = std::env::var("NOSAME").is_ok(); let mut pre_same = 0u64;
    let pk16 = |m: &Vec<u64>| -> Vec<u128> { m.iter().map(|&mm_| { let mut w128 = 0u128; for t in 0..16 { let p = odd[t]; let mut s = 0u64; let mut b = mm_; while b != 0 { let z = b.trailing_zeros() as usize; s += ivt[t][z]; b &= b - 1; } if (mm_ >> pidx[t]) & 1 == 1 { s += p - tp[t]; } w128 |= ((s % p) as u128) << (8 * t); } w128 }).collect() };
    let (q1, q2, qv) = if pv { (pk16(&s1.m), pk16(&s2.m), pk16(&v.m)) } else { (vec![], vec![], vec![]) };
    let forb = |a: u128, c: u128| -> u128 { let mut f = 0u128; for t in 0..16 { let p = odd[t]; let s = (((a >> (8 * t)) & 255) + ((c >> (8 * t)) & 255)) as u64 % p; f |= (((p - s) % p) as u128) << (8 * t); } f };
    const LO: u128 = 0x01010101010101010101010101010101; const HI: u128 = 0x80808080808080808080808080808080; const K7F: u128 = 0x7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f;
    let hzf = |m: &Vec<u64>| -> Vec<u128> { m.iter().map(|&mm_| { let mut h = 0u128; for t in 0..16 { if (mm_ >> pidx[t]) & 1 == 1 { h |= 0x80u128 << (8 * t); } } h }).collect() };
    let (h1, h2, hv) = if pv { (hzf(&s1.m), hzf(&s2.m), hzf(&v.m)) } else { (vec![], vec![], vec![]) };
    let mut acc = vec![0u8; 32 * 16];
    for ci in 0..32usize { for cj in 0..16usize {
        let has2 = (ci >> 4) as u8; let cpar = (((ci >> 3) ^ (cj >> 3)) & 1) as u8; let s8 = ((ci + cj) & 7) as u64; let s4 = s8 & 3;
        let opp = nofilter || if tcls == 2 { if has2 == 1 { cpar == 0 } else { cpar == 1 } }
                  else if has2 == 1 { cpar == 0 && s4 == ((sw8 + tcl_val + 2) & 3) } else { cpar == 1 && s4 == ((6 - tcl_val) & 3) };
        let sa_b = nofilter || (if has2 == 1 { cpar == 1 && ((sw8 + 8 - s8) & 7) == 2 } else { cpar == 0 && ((s4 + usum4) & 3) == 2 });
        let sb_b = nofilter || (if has2 == 0 { cpar == 0 && s8 == 2 } else { cpar == 1 && ((sw8 + 8 - s8 + usum4) & 3) == 2 });
        acc[ci * 16 + cj] = (opp as u8) | ((sa_b as u8) << 1) | ((sb_b as u8) << 2); } }
    let mut bi = off;
    while bi < v.k.len() {
        let b = v.k[bi] as i128; bcount += 1;
        let (lo_b, hi_b) = (lo - b, hi - b);
        let (mut jhi, mut jlo) = (n2l, n2l);
        let cvb = cv[bi];
        for i in 0..s1.k.len() {
            let a1 = s1.k[i] as i128; let thi = hi_b - a1; if thi < 0 { break; } let tlo = lo_b - a1;
            #[cfg(not(pre))] {
            while jhi > 0 && (s2.k[jhi - 1] as i128) > thi { jhi -= 1; }
            while jlo > 0 && (s2.k[jlo - 1] as i128) >= tlo { jlo -= 1; } }
            #[cfg(pre)] {
            // prefix p = k >> PS; p > tp implies k > t; p < tp implies k < t; equal: exact compare
            let tph = (thi >> PS) as u64; let tpl = if tlo < 0 { 0u64 } else { (tlo >> PS) as u64 }; let tlo_neg = tlo < 0;
            while jhi > 0 { let p = kp[jhi - 1]; if p > tph || (p == tph && (s2.k[jhi - 1] as i128) > thi) { jhi -= 1; } else { break; } }
            while jlo > 0 { let p = kp[jlo - 1]; if tlo_neg || p > tpl || (p == tpl && (s2.k[jlo - 1] as i128) >= tlo) { jlo -= 1; } else { break; } } }
            let row = &acc[(((c1[i] ^ cvb) & 0x18) | ((c1[i].wrapping_add(cvb)) & 7)) as usize * 16..][..16]; let mut fq: u128 = 0; let mut fqset = false;
            if sampmod == 0 {
                hits += (jhi - jlo) as u64;
                let mut j = jlo;
                while j < jhi { if row[c2[j] as usize] != 0 { break; } j += 1; }
                if j == jhi { skipped += (jhi - jlo) as u64; continue; }
                skipped += (j - jlo) as u64;
                while j < jhi {
                    let fl = row[c2[j] as usize]; if fl == 0 { skipped += 1; j += 1; continue; }
                    #[cfg(prof)] { opp_ok_n += fl as u64; j += 1; continue; }
                    let x = s1.k[i] + s2.k[j] + v.k[bi];
                    let (opp0, sa_b0, sb_b0) = (fl & 1 != 0, fl & 2 != 0, fl & 4 != 0); let (opp, sa_b, sb_b) = if pv { if !fqset { fq = forb(q1[i], qv[bi]); fqset = true; } let x = q2[j] ^ fq; let nz = (x + K7F) & HI; let inz = h1[i] | h2[j] | hv[bi]; let o = opp0 && nz == HI; let a = sa_b0 && (nz & inz) == 0; let b = sb_b0 && (nz & !inz & HI) == 0; if opp0 { pf_in += 1; } if o { pf_out += 1; } if sa_b0 || sb_b0 { sm_in += 1; } if a || b { sm_out += 1; } (o, a, b) } else { (opp0, sa_b0, sb_b0) }; let (sa_b, sb_b) = if nss { (false, false) } else { (sa_b, sb_b) }; if sa_b || sb_b { pre_same += 1; }
                                    if !(opp || sa_b || sb_b) { skipped += 1; j += 1; continue; }
                let lr = fci(ltot - 2 * (s1.l[i] + s2.l[j] + v.l[bi])) * isc;
                let sa = sa_b && (nofilter || lr >= lna); let sb_f = sb_b && (nofilter || lr <= lnb);
                if opp { opp_ok_n += 1; } if sa { sa_ok_n += 1; } if sb_f { sb_ok_n += 1; }
                if !(opp || sa || sb_f) { skipped += 1; j += 1; continue; }
                if maxp == usize::MAX { println!("ALL {}", s1.m[i] | s2.m[j] | v.m[bi]); }
                let eps = if r2 != 0 { (fcv(r1 - x) * isc) * (fcv(r2 - x) * isc) } else { let xf = fcv(x) * isc; 1.0 - xf * (sgf - xf) };
                let xf = fcv(x) * isc; let xp = sgf - xf;
                let lnd = s1.l[i] + s2.l[j] + v.l[bi];
                let _ = lnd; let rho = lr.exp();
                if !(eps > 0.0) { nonpos += 1; j += 1; continue; }
                let u = (xp + rho) / eps; let y = (xf + 1.0 / rho) / eps;
                let (sm, is_u) = if u < y { (u, true) } else { (y, false) };
                if (printed < maxp && maxp != usize::MAX) || (sampmod > 0 && (hits % sampmod == 0 || eps < 1e-12)) {
                    if printed < maxp || sampmod > 0 { printed += 1; println!("SAMP mask {} eps {:.17e} u {:.17e} y {:.17e}", s1.m[i] | s2.m[j] | v.m[bi], eps, u, y); } }
                if sm >= 1e9 { big += 1; }
                let tol = 1e-14 * sm + 1e-28 / (eps * eps);
                if !opp { } else if tol >= 0.25 { nofloat += 1; println!("NOFLOAT mask {} eps {:.17e}", s1.m[i] | s2.m[j] | v.m[bi], eps); }
                else if sm >= 0.5 { let c = sm.round(); if (sm - c).abs() < tol { fpass += 1;
                    let cq = (c as u64) % Q;
                    let (d1, n1v, e1, f1) = (s1.d[i], s1.nn[i], s1.dc[i], s1.nc[i]);
                    let (d2, n2v, e2, f2) = (s2.d[j], s2.nn[j], s2.dc[j], s2.nc[j]);
                    let (d3, n3v, e3, f3) = (v.d[bi], v.nn[bi], v.dc[bi], v.nc[bi]);
                    let dd = mm(mm(d1, d2), d3);
                    let nn = ad(ad(mm(mm(n1v, d2), d3), mm(mm(d1, n2v), d3)), mm(mm(d1, d2), n3v));
                    let dcc = mm(mm(e1, e2), e3);
                    let ncc = ad(ad(mm(mm(f1, e2), e3), mm(mm(e1, f2), e3)), mm(mm(e1, e2), f3));
                    let delta = sb(mm(dd, dcc), mm(nn, ncc));
                    let lhs = mm(cq, delta);
                    let rhs = if is_u { ad(mm(ncc, dd), mm(dcc, dcc)) } else { ad(mm(nn, dcc), mm(dd, dd)) };
                    if lhs == rhs { modq += 1; println!("SURV mask {} cand {} {} eps {:.9e}", s1.m[i] | s2.m[j] | v.m[bi], c, if is_u { "u" } else { "y" }, eps); } } }
                if sa && rho * eps * eps >= 4.0 * xp * (1.0 - 1e-6) { sfa += 1; let (ys, tl) = same_cand(eps, xp, rho);
                    if tl >= 0.25 { sna += 1; println!("SAMENOFLOAT A mask {} eps {:.9e}", s1.m[i] | s2.m[j] | v.m[bi], eps); }
                    else if ys >= 0.5 { let c = ys.round(); if (ys - c).abs() < tl { let cq = (c as u64) % Q; let (dd, nn, dcc, ncc) = getq(&s1, i, &s2, j, &v, bi); let _ = nn;
                        let delta = sb(mm(dd, dcc), mm(nn, ncc)); let t = ad(sb(mm(mm(dd, dd), mm(cq, cq)), mm(delta, cq)), mm(dd, ncc));
                        if t == 0 { ssa += 1; println!("SAMESURV A mask {} cand {} eps {:.9e}", s1.m[i] | s2.m[j] | v.m[bi], c, eps); } } } }
                if sb_f && eps * eps >= 4.0 * xf * rho * (1.0 - 1e-6) { sfb += 1; let (ys, tl) = same_cand(eps, xf, 1.0 / rho);
                    if tl >= 0.25 { snb += 1; println!("SAMENOFLOAT B mask {} eps {:.9e}", s1.m[i] | s2.m[j] | v.m[bi], eps); }
                    else if ys >= 0.5 { let c = ys.round(); if (ys - c).abs() < tl { let cq = (c as u64) % Q; let (dd, nn, dcc, ncc) = getq(&s1, i, &s2, j, &v, bi);
                        let delta = sb(mm(dd, dcc), mm(nn, ncc)); let t = ad(sb(mm(mm(dcc, dcc), mm(cq, cq)), mm(delta, cq)), mm(dcc, nn));
                        if t == 0 { ssb += 1; println!("SAMESURV B mask {} cand {} eps {:.9e}", s1.m[i] | s2.m[j] | v.m[bi], c, eps); } } } }
                j += 1;
                }
                continue;
            }
            let mut j = jlo;
            while j < jhi {
                let x = s1.k[i] + s2.k[j] + v.k[bi]; hits += 1;
                let fl = row[c2[j] as usize];
                let (opp, sa_b, sb_b) = (fl & 1 != 0, fl & 2 != 0, fl & 4 != 0);
                if sampmod > 0 && hits % sampmod == 0 { let lrd = ((ltot - 2 * (s1.l[i] + s2.l[j] + v.l[bi])) as f64) / sc; println!("DBG mask {} opp {} sa {} sb {} lr {:.6}", s1.m[i] | s2.m[j] | v.m[bi], opp as u8, (sa_b && lrd >= lna) as u8, (sb_b && lrd <= lnb) as u8, lrd); }
                if !(opp || sa_b || sb_b) { skipped += 1; j += 1; continue; }
                let lr = fci(ltot - 2 * (s1.l[i] + s2.l[j] + v.l[bi])) * isc;
                let sa = sa_b && (nofilter || lr >= lna); let sb_f = sb_b && (nofilter || lr <= lnb);
                if opp { opp_ok_n += 1; } if sa { sa_ok_n += 1; } if sb_f { sb_ok_n += 1; }
                if !(opp || sa || sb_f) { skipped += 1; j += 1; continue; }
                if maxp == usize::MAX { println!("ALL {}", s1.m[i] | s2.m[j] | v.m[bi]); }
                let eps = if r2 != 0 { ((r1 - x) as f64 / sc) * ((r2 - x) as f64 / sc) } else { let xf = x as f64 / sc; 1.0 - xf * (sgf - xf) };
                let xf = x as f64 / sc; let xp = sg as f64 / sc - xf;
                let lnd = s1.l[i] + s2.l[j] + v.l[bi];
                let rho = ((ltot - 2 * lnd) as f64 / sc).exp();
                if !(eps > 0.0) { nonpos += 1; j += 1; continue; }
                let u = (xp + rho) / eps; let y = (xf + 1.0 / rho) / eps;
                let (sm, is_u) = if u < y { (u, true) } else { (y, false) };
                if (printed < maxp && maxp != usize::MAX) || (sampmod > 0 && (hits % sampmod == 0 || eps < 1e-12)) {
                    if printed < maxp || sampmod > 0 { printed += 1; println!("SAMP mask {} eps {:.17e} u {:.17e} y {:.17e}", s1.m[i] | s2.m[j] | v.m[bi], eps, u, y); } }
                if sm >= 1e9 { big += 1; }
                let tol = 1e-14 * sm + 1e-28 / (eps * eps);
                if !opp { } else if tol >= 0.25 { nofloat += 1; println!("NOFLOAT mask {} eps {:.17e}", s1.m[i] | s2.m[j] | v.m[bi], eps); }
                else if sm >= 0.5 { let c = sm.round(); if (sm - c).abs() < tol { fpass += 1;
                    let cq = (c as u64) % Q;
                    let (d1, n1v, e1, f1) = (s1.d[i], s1.nn[i], s1.dc[i], s1.nc[i]);
                    let (d2, n2v, e2, f2) = (s2.d[j], s2.nn[j], s2.dc[j], s2.nc[j]);
                    let (d3, n3v, e3, f3) = (v.d[bi], v.nn[bi], v.dc[bi], v.nc[bi]);
                    let dd = mm(mm(d1, d2), d3);
                    let nn = ad(ad(mm(mm(n1v, d2), d3), mm(mm(d1, n2v), d3)), mm(mm(d1, d2), n3v));
                    let dcc = mm(mm(e1, e2), e3);
                    let ncc = ad(ad(mm(mm(f1, e2), e3), mm(mm(e1, f2), e3)), mm(mm(e1, e2), f3));
                    let delta = sb(mm(dd, dcc), mm(nn, ncc));
                    let lhs = mm(cq, delta);
                    let rhs = if is_u { ad(mm(ncc, dd), mm(dcc, dcc)) } else { ad(mm(nn, dcc), mm(dd, dd)) };
                    if lhs == rhs { modq += 1; println!("SURV mask {} cand {} {} eps {:.9e}", s1.m[i] | s2.m[j] | v.m[bi], c, if is_u { "u" } else { "y" }, eps); } } }
                if sa && rho * eps * eps >= 4.0 * xp * (1.0 - 1e-6) { sfa += 1; let (ys, tl) = same_cand(eps, xp, rho);
                    if tl >= 0.25 { sna += 1; println!("SAMENOFLOAT A mask {} eps {:.9e}", s1.m[i] | s2.m[j] | v.m[bi], eps); }
                    else if ys >= 0.5 { let c = ys.round(); if (ys - c).abs() < tl { let cq = (c as u64) % Q; let (dd, nn, dcc, ncc) = getq(&s1, i, &s2, j, &v, bi); let _ = nn;
                        let delta = sb(mm(dd, dcc), mm(nn, ncc)); let t = ad(sb(mm(mm(dd, dd), mm(cq, cq)), mm(delta, cq)), mm(dd, ncc));
                        if t == 0 { ssa += 1; println!("SAMESURV A mask {} cand {} eps {:.9e}", s1.m[i] | s2.m[j] | v.m[bi], c, eps); } } } }
                if sb_f && eps * eps >= 4.0 * xf * rho * (1.0 - 1e-6) { sfb += 1; let (ys, tl) = same_cand(eps, xf, 1.0 / rho);
                    if tl >= 0.25 { snb += 1; println!("SAMENOFLOAT B mask {} eps {:.9e}", s1.m[i] | s2.m[j] | v.m[bi], eps); }
                    else if ys >= 0.5 { let c = ys.round(); if (ys - c).abs() < tl { let cq = (c as u64) % Q; let (dd, nn, dcc, ncc) = getq(&s1, i, &s2, j, &v, bi);
                        let delta = sb(mm(dd, dcc), mm(nn, ncc)); let t = ad(sb(mm(mm(dcc, dcc), mm(cq, cq)), mm(delta, cq)), mm(dcc, nn));
                        if t == 0 { ssb += 1; println!("SAMESURV B mask {} cand {} eps {:.9e}", s1.m[i] | s2.m[j] | v.m[bi], c, eps); } } } }
                j += 1;
            }
        }
        bi += stride;
    }
    let el = t0.elapsed().as_secs_f64();
    println!("RESULT blocks {} hits {} floatpass {} modq {} nofloat {} big {} nonpos {} sameA(disc) {} sameA(nofloat) {} sameA(surv) {} sameB(disc) {} sameB(nofloat) {} sameB(surv) {} secs {:.2} hits/s {:.3e}", bcount, hits, fpass, modq, nofloat, big, nonpos, sfa, sna, ssa, sfb, snb, ssb, el, hits as f64 / el);
    println!("PRESAME {} SAMEPF in {} out {}", pre_same, sm_in, sm_out); println!("PF k {} in {} out {} rate {:.4}", pfk, pf_in, pf_out, pf_out as f64 / pf_in.max(1) as f64);
    println!("FILTER skipped {} opp_ok {} sa_ok {} sb_ok {} tcls {} n1w {}", skipped, opp_ok_n, sa_ok_n, sb_ok_n, tcls, n1w);
}
