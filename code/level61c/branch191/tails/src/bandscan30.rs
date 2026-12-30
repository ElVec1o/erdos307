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
// bandscan25 = bandscan24 with the experiment-only build switches removed (cfg ku6 / ku8 / ku9, x0 / x1 / x3, nb16 / nb32): KU = 10, two extra
// residue bitmaps (17, 19), NB = 64 are fixed.  No other change: same lists, same tests, same counters.  Fallback switches kept: NOX, NOFLAT,
// NOWALKB, NOSKIP, NOTILE, NOFF, NOBS, NOWTAB, NODIR, NOBIG, NOTRIM, NOFAST; audits: XCHK, SKIPCHK, BIGCHK, PRECHK, PREDROP=2.
// bandscan26 = bandscan25 with a lighter flat word stage (wflat only; see the note there): KM = 6 slots per word instead of 10, the bits
// after the KM-th of a word and the whole same-side list f2 are written after the word loop from two word lists.  Same entries, same tests.
// bandscan30 = bandscan29 with a faster per-process SETUP (four changes, each marked "bandscan30 (setup only)"): the in-place merge of
// build takes its choice as a value while both lists are nonempty; s8 comes from byte tables; the packed residues q1, q2, qv are summed
// in a NEON register (pk16n); the walk table wt is built by counting.  The tables are the bandscan29 tables entry by entry (cfg diag
// compares s8, q1, q2, qv and wt with the old code on every entry); the scan (walkb, pflat, wflat, fflat, sflat, the consumers, every
// rule) is the bandscan29 text.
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
fn build(pr: &[u64], lnf: &[i128], shift: u32, full: bool) -> L {
    let (mut k, mut m, mut l) = (vec![0u128], vec![0u64], vec![0i128]);
    let (mut d, mut nn) = (vec![1u64], vec![0u64]);
    // bandscan20 (env NOTRIM=1: off): the three lists are merged in place, from the back, in vectors of the final size (no half-size
    // generations left behind).  Same order as the forward merge below: there the old element goes first on ties, so from the back the
    // shifted one is taken first.  In place: with a (b) old (shifted) elements left, the write index is a + b - 1 >= max(a, b) - 1, and it
    // equals max(a, b) - 1 only when the other count is 0, i.e. when the element written is the one just read.
    if !full && std::env::var("NOTRIM").is_err() {
        let tot = 1usize << pr.len(); k = vec![0u128; tot]; m = vec![0u64; tot]; l = vec![0i128; tot]; let mut n = 1usize;
        for (i, &p) in pr.iter().enumerate() {
            let r = recip(p); let lp = lnf[i]; let bit = 1u64 << (shift as usize + i);
            let (mut a, mut b, mut w) = (n, n, 2 * n);
            // bandscan30 (setup only): while both lists are nonempty (a > 0 and b > 0) the choice t = take_new = (k[b - 1] + r >= k[a - 1])
            // is used as a value (selects) instead of a branch; the same choice as below, the same three writes at the same index w, in the
            // same order.  Indices: w = a + b at the loop test, so 0 <= w - 1, a - 1, b - 1 < tot.  The bandscan20 loop below then finishes
            // the list that is left (a = 0 or b = 0) with its own text.
            { let (kq, mq, lq) = (k.as_mut_ptr(), m.as_mut_ptr(), l.as_mut_ptr());
              while a > 0 && b > 0 { w -= 1; unsafe {
                let kn = *kq.add(b - 1) + r; let ko = *kq.add(a - 1); let t = kn >= ko; let s = if t { b - 1 } else { a - 1 };
                *kq.add(w) = if t { kn } else { ko }; *mq.add(w) = *mq.add(s) | (if t { bit } else { 0 }); *lq.add(w) = *lq.add(s) + (if t { lp } else { 0 });
                b -= t as usize; a -= !t as usize; } } }
            while w > 0 { w -= 1;
                let take_new = a == 0 || (b > 0 && k[b - 1] + r >= k[a - 1]);
                if take_new { b -= 1; let (kk, mk, ll) = (k[b] + r, m[b] | bit, l[b] + lp); k[w] = kk; m[w] = mk; l[w] = ll; }
                else { a -= 1; let (kk, mk, ll) = (k[a], m[a], l[a]); k[w] = kk; m[w] = mk; l[w] = ll; }
            }
            n *= 2;
        }
    } else {
    for (i, &p) in pr.iter().enumerate() {
        let r = recip(p); let lp = lnf[i]; let n = k.len(); let pq = p % Q;
        let mut nk = Vec::with_capacity(2 * n); let mut nm = Vec::with_capacity(2 * n); let mut nl = Vec::with_capacity(2 * n);
        let mut nd = Vec::with_capacity(if full { 2 * n } else { 0 }); let mut nnn = Vec::with_capacity(if full { 2 * n } else { 0 });
        let (mut a, mut b) = (0usize, 0usize);
        while a < n || b < n {
            let take_old = b == n || (a < n && k[a] <= k[b] + r);
            if take_old { nk.push(k[a]); nm.push(m[a]); nl.push(l[a]); if full { nd.push(d[a]); nnn.push(nn[a]); } a += 1; }
            else { nk.push(k[b] + r); nm.push(m[b] | (1u64 << (shift as usize + i))); nl.push(l[b] + lp); if full { nd.push(mm(d[b], pq)); nnn.push(ad(mm(nn[b], pq), d[b])); } b += 1; }
        }
        k = nk; m = nm; l = nl; d = nd; nn = nnn;
    }
    }
    let len = pr.len(); let (mut dc, mut nc) = (vec![], vec![]);
    if full { for idx in 0..k.len() {
        let (mut dd, mut nnx) = (1u64, 0u64);
        for i in 0..len { if (m[idx] >> (shift as usize + i)) & 1 == 0 { let pq = pr[i] % Q; nnx = ad(mm(nnx, pq), dd); dd = mm(dd, pq); } }
        dc.push(dd); nc.push(nnx);
    } }
    let (mut pc, mut s8) = (Vec::with_capacity(k.len()), Vec::with_capacity(k.len()));
    // bandscan30 (setup only): s8 = (sum of the primes of the entry) mod 8 from byte tables instead of a loop over the len primes.
    // st8[256 c + x] = sum of (pr[8 c + b] mod 8) over the set bits b of x with 8 c + b < len (at most 8 * 7 = 56, no wrap in u8); the sum
    // of the nch <= 8 table values (mod 256, 256 = 0 mod 8) is congruent mod 8 to the old s = sum of pr[i] over the bits shift + i, i < len,
    // of m: bit shift + i of m is bit i - 8 c of byte c of m >> shift.  cfg diag: every entry is compared with the old loop.
    let nch = (len + 7) / 8; assert!(nch <= 8 && (shift as usize) < 64); let mut st8 = vec![0u8; nch * 256];
    for c in 0..nch { for x in 1..256usize { let i = 8 * c + x.trailing_zeros() as usize; st8[c * 256 + x] = st8[c * 256 + (x & (x - 1))] + if i < len { (pr[i] & 7) as u8 } else { 0 }; } }
    for idx in 0..k.len() { let x = m[idx] >> shift; let mut s = 0u8; for c in 0..nch { s = s.wrapping_add(st8[c * 256 + ((x >> (8 * c)) & 255) as usize]); }
        #[cfg(diag)] { let mut s0 = 0u64; for i in 0..len { s0 += pr[i] * ((m[idx] >> (shift as usize + i)) & 1); } assert!((s0 & 7) as u8 == s & 7, "bandscan30: s8 table differs"); }
        pc.push((m[idx].count_ones() & 1) as u8); s8.push(s & 7); }
    L { k, m, l, d, nn, dc, nc, pc, s8 }
}
// (D, N, D', N') mod Q of Z = mask and its complement in W, straight from the mask (same residues as the composed getq)
fn getq2(w: &[u64], mask: u64) -> (u64, u64, u64, u64) {
    let (mut d, mut n, mut e, mut f) = (1u64, 0u64, 1u64, 0u64);
    for (i, &p) in w.iter().enumerate() { let pq = p % Q; if (mask >> i) & 1 == 1 { n = ad(mm(n, pq), d); d = mm(d, pq); } else { f = ad(mm(f, pq), e); e = mm(e, pq); } }
    (d, n, e, f)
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
// bandscan20: bitmap words of one window.  Per 64 S2 entries the array holds WS words: CW class patterns, then the "residue = v" bitmaps
// at 3, 5, 7, 11, 13 (3 + 5 + 7 + 11 + 13 = 39 words, one spare).  of = word offsets (class patterns of opposite / same A / same B, then the
// forbidden residue at each of the five primes), z[t] = all ones iff the prime t is not in Z.  For each word of the window it forms
// u = o & !(sa | sb) and u2 = sa | sb (formulas of bandscan15, unchanged) and writes the S2 indices of the set bits of u to fa and of u2
// to f2, in increasing order (KU resp. 2 slots without a branch, then a loop for the rest; a slot of an exhausted word writes one entry
// past the end of the list and does not advance it).  Returns the two counts.  dg = diagnostic popcounts (cfg diag only).
const CW: usize = 32; const KU: usize = 10; // KU: measured again in bandscan22 (8 and 12: +3 to +4% cycles)
// bandscan24: NXP = 2 more "residue = v" bitmaps (the odd primes number 5, 6 = 17, 19; a third one, 23, was measured in bandscan24: no gain),
// stored behind the 72 words of bandscan20 (word 71 is the spare, never set: the all-zero row ZROW).  They are used ONLY to remove entries
// from the opposite-only list fa: u = o & !(sa | sb) & !(m17 | m19 ..), where m_p = the entries whose residue at p equals the forbidden one.
// Sound (same predicate as the 16-prime test): such an entry has byte 5 + k of q2 equal to byte 5 + k of vfq, so the exact 16-prime test
// of an opposite-only candidate (no byte may match) rejects it in every path (tested first, or after the pre-test for a kept / big lane).
// The list f2 (sa | sb) and its flags are not touched.  env NOX=1: the extra rows point to ZROW (bandscan22 lists); env XCHK=1: every entry
// removed by the extra rows is tested with the exact 16-prime compare (xaudit: tested / violations).
const NXP: usize = 2;
const XPR: [usize; 3] = [17, 19, 23]; const XOFF: [usize; 4] = [72, 89, 108, 131]; const WS: usize = XOFF[NXP]; const ZROW: usize = 71; const NPK: usize = 8 + NXP;
struct AU { q2p: *const u8, vfqp: *const u8, n: u64, v: u64 }
#[inline(never)] #[cold]
unsafe fn xaudit(au: *mut AU, mut dr: u64, base: u32) { use std::arch::aarch64::*; let a = &mut *au;
    while dr != 0 { let e = base.wrapping_add(dr.trailing_zeros()); dr &= dr - 1; let (j, tg) = ((e & JM) as usize, (e >> TSH) as usize);
        a.n += 1; a.v += (vmaxvq_u8(vceqq_u8(vld1q_u8(a.q2p.add(16 * j)), vld1q_u8(a.vfqp.add(16 * tg)))) == 0) as u64; } }
// bandscan22 slots: the KU slots write fa[na + k] = base + (position of the k-th set bit of u), k < KU, at fixed offsets (slots past the last
// set bit write base + 64, beyond the list end, overwritten by the next word or never read), the loop writes the bits after the KU-th when
// popcount(u) > KU, and na advances by popcount(u): the same list as before (bits of u in increasing order).
#[inline(never)]
unsafe fn wstage<const A: bool>(mut p: *const u64, of: &[usize; NPK], z: &[u64; 5], nw: usize, mfirst: u64, mlast: u64, base0: usize, fa: *mut u32, f2: *mut u32, _dg: &mut [u64; 3], au: *mut AU) -> (usize, usize) {
    let (ko, ka, kb, o3, o5, o7, o11, o13) = (of[0], of[1], of[2], of[3], of[4], of[5], of[6], of[7]); let (z0, z1, z2, z3, z4) = (z[0], z[1], z[2], z[3], z[4]);
    let mut wm = mfirst; let (mut na, mut n2) = (0usize, 0usize); let mut base = base0 as u32;
    for t in 0..nw {
        if t + 1 == nw { wm &= mlast; }
        let (m3, m5, m7, m11, m13) = (*p.add(o3), *p.add(o5), *p.add(o7), *p.add(o11), *p.add(o13));
        let (xo, xa, xb) = (*p.add(ko) & wm, *p.add(ka) & wm, *p.add(kb) & wm);
        let o = xo & !(m3 | m5 | m7 | m11 | m13);
        let sa = xa & (m3 | z0) & (m5 | z1) & (m7 | z2) & (m11 | z3) & (m13 | z4);
        let sb = xb & !((z0 & !m3) | (z1 & !m5) | (z2 & !m7) | (z3 & !m11) | (z4 & !m13));
        let mut mx = 0u64; for k in 0..NXP { mx |= *p.add(of[8 + k]); }
        let mut u2 = sa | sb; let uo = o & !u2; let u = uo & !mx;
        if A && (uo & mx) != 0 { xaudit(au, uo & mx, base); }
        #[cfg(diag)] { _dg[0] += xo.count_ones() as u64; _dg[1] += (xa | xb).count_ones() as u64; _dg[2] += (uo & mx).count_ones() as u64; }
        { let n = u.count_ones() as usize; let q = fa.add(na); let mut ur = u.reverse_bits();
            for k in 0..KU { let t = ur.leading_zeros(); *q.add(k) = base + t; ur &= !((1u64 << 63).wrapping_shr(t)); }
            if n > KU { let mut k = KU; while ur != 0 { let t = ur.leading_zeros(); *q.add(k) = base + t; k += 1; ur &= !((1u64 << 63) >> t); } }
            na += n; }
        for _ in 0..2 { *f2.add(n2) = base + u2.trailing_zeros(); n2 += (u2 != 0) as usize; u2 &= u2.wrapping_sub(1); }
        while u2 != 0 { *f2.add(n2) = base + u2.trailing_zeros(); n2 += 1; u2 &= u2 - 1; }
        p = p.add(WS); wm = !0u64; base += 64;
    }
    (na, n2)
}
// bandscan22 flat word stage.  One loop over all bitmap words of a batch of pairs (same V): pw[r] holds, for the pair with tag r, the eight
// word pointers of its first window word (class patterns o / A / B, forbidden-residue bitmaps at 3, 5, 7, 11, 13), z, the two edge masks,
// the number of words and base = (first S2 index of the word) | r << TSH.  The words are visited pair by pair, in order, with the same
// formulas as wstage (sb in the equivalent form xb & !OR_t(z_t & !m_t)), so the lists fa (bits of u) and f2 (bits of u2) are the
// concatenation of the per-pair lists of wstage, each entry carrying the pair tag in the bits >= TSH (needs n2l <= 2^TSH, tags < 2^(32-TSH)).
// The step to the next pair is a select, not a branch: the trip count is the total number of words.
// bandscan26 word lists.  The word loop of wflat writes only the first KM set bits of u (lowest first) to fa and stores, without a branch,
// (the remaining bits of the reversed word, base) in ov (kept iff popcount(u) > KM) and (u2, base) in o2 (kept iff u2 != 0).  After the
// loop the ov records give the remaining bits of u (KO slots, then the old loop when more than KM + KO = 10 bits were set) and the o2
// records give f2 with the old two slots + loop.  f2 is the same list in the same order as in bandscan25; fa holds the same entries
// (every set bit of every u exactly once, with the same base = S2 index | tag << TSH) in another order: first the up to KM lowest bits of
// each word in word order, then the remaining bits in word order.  The order of fa within a batch is free (note at `flat`: the consumers
// fflat, the diag count and the sv consumer treat the entries one by one).  No entry is dropped or added: no new discard rule.
// Buffers: ov and o2 have n2l / 64 + 2 NB + 2 records; a batch has at most th / 64 + 2 wn <= n2l / 64 + 2 NB words (th <= n2l is the
// batch guard, wn <= NB) and a record is stored at an index < number of words.  fa slack: a word writes at most KM <= 10 entries past na.
const KM: usize = 6; const KO: usize = 4;
const TSH: u32 = 26; const JM: u32 = (1u32 << TSH) - 1;
// bandscan27 pair record PW: one cache line (64 bytes) instead of 152 bytes.  The ten word pointers pk[k] of bandscan22..26 are replaced
// by pb (= address of the block of WS words of the first window word) and ten row offsets as bytes: of[t] = CW + POFF[t] + (forbidden
// residue at the prime 3, 5, 7, 11, 13), t < 5; of[5 + k] = row of the extra prime k (xbs[k] + residue, or ZROW with NOX=1); of[8], of[9],
// of[10] = the class rows o / A / B (rowpat).  So pb + of[.] is the old pk[.] (all rows < WS <= 256, asserted where cofv is built), and
// wflat reads the same ten words.  The five masks z[t] are replaced by hz = the low 8 bytes of vhz: z_t = all ones iff bit 7 of byte t of
// hz is clear, which is the old ((hzl >> (8 t + 7)) & 1) - 1, now formed in wflat.  Same values, same formulas for o, sa, sb, mx: no rule
// is added or changed, and fa / f2 are the bandscan26 lists.
#[repr(C, align(64))] #[derive(Clone, Copy)] struct PW { pb: *const u64, of: [u8; 16], hz: u64, mfirst: u64, mlast: u64, nw: usize, base: u64 }
#[inline(never)]
// bandscan28: the word loop runs pair by pair (wn = number of pairs of the batch) with the constants of the pair read once from its PW
// record: the ten row offsets, z_0..z_4, nw, the edge masks, base and pb are loop invariants of the inner loop over the nw >= 1 words of
// the pair, where bandscan22..27 read them again for every word of one loop over all words.  The words are visited in the same order with
// the same values: word t of a pair has pb = dd.pb + t WS, base = dd.base + 64 t (mod 2^32) and wm = (mfirst if t = 0) & (mlast if
// t = nw - 1), as before.  So fa, ov, o2 and f2 are the bandscan27 lists, entry by entry and in the same order; the price is one loop
// exit branch per pair (measured: -3.7% of a run in the stage-repeat build, see GATE.md).
// bandscan29: the same words with the same values, written so that the compiler keeps the pair constants in registers.  (a) The body of
// a word is the macro word!(wm) (the bandscan28 statements; the edge mask is its argument) and a pair is: first word with wm = mfirst
// (& mlast when nw = 1), then, when nw > 1, nw - 2 middle words with wm = all ones and the last word with wm = mlast.  These are the
// three values that "wm = mfirst; wm &= mlast | ((t + 1 == nw) - 1); ...; wm = ones" gave for t = 0, 0 < t < nw - 1 and t = nw - 1.
// A record with nw = 0 is skipped as before (there is none: walkb writes only nonempty windows).  (b) The list positions are cursors:
// q = fa + na, ovq = ov + no, o2q = o2 + nq, advanced by the same amounts (min(n, KM), n > KM, u2 != 0); na, no, nq are the cursor
// differences after the loop.  Every store goes to the same address with the same value in the same order: fa, ov, o2, f2 are the
// bandscan28 lists.  No rule is added or changed.  (Measured: 10.6 instructions per word less, see GATE.md.)
unsafe fn wflat<const A: bool>(pw: *const PW, wn: usize, fa: *mut u32, f2: *mut u32, _dg: &mut [u64; 3], au: *mut AU, ov: *mut [u64; 2], o2: *mut [u64; 2]) -> (usize, usize) {
    let mut n2 = 0usize; let (mut q, mut ovq, mut o2q) = (fa, ov, o2);
    for r in 0..wn { let dd = &*pw.add(r);
      let (o3, o5, o7, o11, o13, ko, ka, kb) = (dd.of[0] as usize, dd.of[1] as usize, dd.of[2] as usize, dd.of[3] as usize, dd.of[4] as usize, dd.of[8] as usize, dd.of[9] as usize, dd.of[10] as usize);
      let ox = [dd.of[5] as usize, dd.of[6] as usize, dd.of[7] as usize];
      let hz = dd.hz; let zt = |t: u32| -> u64 { !(((hz << (56 - 8 * t)) as i64 >> 63) as u64) }; // z_t = all ones iff bit 7 of byte t of hz is clear (= ((hz >> (8 t + 7)) & 1) - 1)
      let (z0, z1, z2, z3, z4) = (zt(0), zt(1), zt(2), zt(3), zt(4));
      let (nw, mlast) = (dd.nw, dd.mlast); if nw == 0 { continue; } let mut base = dd.base as u32; let mut pb = dd.pb;
      macro_rules! word { ($wm:expr) => { { let wm: u64 = $wm;
        let (m3, m5, m7, m11, m13) = (*pb.add(o3), *pb.add(o5), *pb.add(o7), *pb.add(o11), *pb.add(o13));
        let (xo, xa, xb) = (*pb.add(ko) & wm, *pb.add(ka) & wm, *pb.add(kb) & wm);
        let o = xo & !(m3 | m5 | m7 | m11 | m13);
        let sa = xa & (m3 | z0) & (m5 | z1) & (m7 | z2) & (m11 | z3) & (m13 | z4);
        let sb = xb & !((z0 & !m3) | (z1 & !m5) | (z2 & !m7) | (z3 & !m11) | (z4 & !m13));
        let mut mx = 0u64; for k in 0..NXP { mx |= *pb.add(ox[k]); }
        let u2 = sa | sb; let uo = o & !u2; let u = uo & !mx;
        if A && (uo & mx) != 0 { xaudit(au, uo & mx, base); }
        #[cfg(diag)] { _dg[0] += xo.count_ones() as u64; _dg[1] += (xa | xb).count_ones() as u64; _dg[2] += (uo & mx).count_ones() as u64; }
        { let n = u.count_ones() as usize; let mut ur = u.reverse_bits();
            for k in 0..KM { let tz = ur.leading_zeros(); *q.add(k) = base.wrapping_add(tz); ur &= !((1u64 << 63).wrapping_shr(tz)); }
            *ovq = [ur, base as u64]; ovq = ovq.add((n > KM) as usize); q = q.add(n.min(KM)); }
        *o2q = [u2, base as u64]; o2q = o2q.add((u2 != 0) as usize);
        pb = pb.add(WS); base = base.wrapping_add(64); } } }
      word!(dd.mfirst & (mlast | ((nw == 1) as u64).wrapping_sub(1)));
      if nw > 1 { for _ in 2..nw { word!(!0u64); } word!(mlast); } let _ = (pb, base); }
    let (mut na, no, nq) = (q.offset_from(fa) as usize, ovq.offset_from(ov) as usize, o2q.offset_from(o2) as usize);
    for r in 0..no { let [mut ur, b] = *ov.add(r); let base = b as u32; let n = ur.count_ones() as usize; let q = fa.add(na);
        for k in 0..KO { let tz = ur.leading_zeros(); *q.add(k) = base.wrapping_add(tz); ur &= !((1u64 << 63).wrapping_shr(tz)); }
        if n > KO { let mut k = KO; while ur != 0 { let tz = ur.leading_zeros(); *q.add(k) = base.wrapping_add(tz); k += 1; ur &= !((1u64 << 63) >> tz); } }
        na += n; }
    for r in 0..nq { let [mut u2, b] = *o2.add(r); let base = b as u32;
        for _ in 0..2 { *f2.add(n2) = base.wrapping_add(u2.trailing_zeros()); n2 += (u2 != 0) as usize; u2 &= u2.wrapping_sub(1); }
        while u2 != 0 { *f2.add(n2) = base.wrapping_add(u2.trailing_zeros()); n2 += 1; u2 &= u2 - 1; }
    }
    (na, n2)
}
// bandscan22 flat float loop (own function, so that the constants stay in registers): the pre-test of the list fa of a batch, two lanes per
// step; lane constants (db = r1q - kq(V) - kq(S1 entry), g1) from kf[tag], forbidden residues from vfq[tag], i << 32 from ih[tag].
// The operations per lane are those of ftest (dh = db - kq2, dhe = dh - dhe0 mod 2^64, same doubles); the constants are built from the same
// scalars as in main.  The caller has written the duplicate fa[natot] = fa[natot - 1]; a lane with index >= natot is never kept or counted.
struct FC { kfp: *const u64, pp2: *const u64, q2p: *const u8, vfqp: *const u8, ihp: *const u64, g: f64, dhe0: u64, c21p: f64, p80q: f64, r1f: f64, p80: f64, sgf: f64, dl: f64, rng: u64, bigm: u64, bigchk: bool }
#[inline(never)]
unsafe fn fflat(x: &FC, fa: *const u32, natot: usize, svp: *mut u64, mut kc: usize) -> (usize, u64) {
    use std::arch::aarch64::*; let (kfp, pp2, q2p, vfqp, ihp, bigchk) = (x.kfp, x.pp2, x.q2p, x.vfqp, x.ihp, x.bigchk);
    let (vg, vdhe0, vc21p, vp80q, vr1f, vp80, vsgf, vdl, vrng, vbigm) = (vdupq_n_f64(x.g), vdupq_n_u64(x.dhe0), vdupq_n_f64(x.c21p), vdupq_n_f64(x.p80q), vdupq_n_f64(x.r1f), vdupq_n_f64(x.p80), vdupq_n_f64(x.sgf), vdupq_n_f64(x.dl), vdupq_n_u64(x.rng), vdupq_n_u64(x.bigm));
    let (vone, vc6, v999, vb_lo, vb_hi) = (vdupq_n_f64(1.0), vdupq_n_f64(1.01e-6), vdupq_n_f64(0.999e9), vdupq_n_f64(1.001e9), vdupq_n_f64(1e11));
    let bm_ = (bigchk as u64) << 31; let mut c = 0usize; let mut nbig = 0u64;
    // bandscan28: the step of bandscan22..27 (two lanes: the entries c, c + 1) is cut in its two halves, with the statements unchanged:
    // lane(c) = the arithmetic up to (sm, far, ok); kept(c, sm, far, ok) = what followed the test "ok is all ones in both lanes => next
    // step" (lane 1 is a real entry iff c + 2 <= natot, the old "c <= natot" after c += 2).  The main loop takes four steps at once and
    // extracts ONE mask (the AND of the four ok) to a general register; if it is not all ones, the steps whose own ok is not all ones go
    // through kept, in increasing c.  A step calls kept iff the old loop did not take "continue" for it, with the same doubles, and the
    // calls are in the same order: sv, kc and nbig are the same.  (Measured: the mask extraction and its branch cost 1.7 cycles per step.)
    let lane = |c: usize| -> (float64x2_t, uint64x2_t, uint64x2_t) { let (ea, eb) = (*fa.add(c), *fa.add(c + 1));
        let (ja, jb, ta, tb) = ((ea & JM) as usize, (eb & JM) as usize, (ea >> TSH) as usize, (eb >> TSH) as usize);
        let a0 = vld1q_u64(kfp.add(2 * ta)); let a1 = vld1q_u64(kfp.add(2 * tb));
        let b0 = vld1q_u64(pp2.add(2 * ja)); let b1 = vld1q_u64(pp2.add(2 * jb));
        let dh = vsubq_u64(vtrn1q_u64(a0, a1), vtrn1q_u64(b0, b1));
        let dhf = vcvtq_f64_u64(dh); let dhe = vsubq_u64(dh, vdhe0);
        let eps = vmulq_f64(dhf, vfmaq_f64(vc21p, dhf, vp80q));
        let xf = vfmsq_f64(vr1f, dhf, vp80); let xp = vsubq_f64(vsgf, xf);
        let gs = vmulq_f64(vreinterpretq_f64_u64(vtrn2q_u64(a0, a1)), vreinterpretq_f64_u64(vtrn2q_u64(b0, b1))); let dz = vmulq_f64(gs, vg); let r = vmulq_f64(dz, dz);
        let nu = vfmaq_f64(vone, xp, r); let ny = vmulq_f64(vaddq_f64(xf, r), r);
        let sm = vdivq_f64(vminq_f64(nu, ny), vmulq_f64(r, eps));
        let fr = vabsq_f64(vsubq_f64(sm, vrndnq_f64(sm))); let thr = vfmaq_f64(vc6, sm, vdl);
        let far = vandq_u64(vcgtq_u64(vrng, dhe), vcgtq_f64(fr, thr)); let ok = vandq_u64(far, vcltq_f64(sm, v999)); (sm, far, ok) };
    let mut kept = |c: usize, sm: float64x2_t, far: uint64x2_t, ok: uint64x2_t| { let (ea, eb) = (*fa.add(c), *fa.add(c + 1)); let v1 = c + 2 <= natot;
        let (ja, jb, ta, tb) = ((ea & JM) as usize, (eb & JM) as usize, (ea >> TSH) as usize, (eb >> TSH) as usize);
        let bg = vandq_u64(vandq_u64(far, vbigm), vandq_u64(vcgtq_f64(sm, vb_lo), vcltq_f64(sm, vb_hi)));
        let okb = if bigchk { ok } else { vorrq_u64(ok, bg) }; let (mut k0, mut k1) = (vgetq_lane_u64::<0>(okb) == 0, (vgetq_lane_u64::<1>(okb) == 0) & v1); let (mut g0, mut g1) = (vgetq_lane_u64::<0>(bg) & 1, vgetq_lane_u64::<1>(bg) & v1 as u64);
        let t0 = vmaxvq_u8(vceqq_u8(vld1q_u8(q2p.add(16 * ja)), vld1q_u8(vfqp.add(16 * ta)))) == 0; let t1 = vmaxvq_u8(vceqq_u8(vld1q_u8(q2p.add(16 * jb)), vld1q_u8(vfqp.add(16 * tb)))) == 0;
        k0 &= t0; k1 &= t1; g0 &= t0 as u64; g1 &= t1 as u64;
        nbig += (g0 + g1) * (1 - bigchk as u64);
        *svp.add(kc) = *ihp.add(ta) | (1u64 << 28) | (g0 * bm_) | ja as u64; kc += k0 as usize;
        *svp.add(kc) = *ihp.add(tb) | (1u64 << 28) | (g1 * bm_) | jb as u64; kc += k1 as usize; };
    let bad = |m: uint64x2_t| -> bool { vminvq_u32(vreinterpretq_u32_u64(m)) == 0 }; // not all ones (the lanes of ok are 0 or all ones)
    while c + 8 <= natot { let (p, q, r, s) = (lane(c), lane(c + 2), lane(c + 4), lane(c + 6));
        if bad(vandq_u64(vandq_u64(p.2, q.2), vandq_u64(r.2, s.2))) { if bad(p.2) { kept(c, p.0, p.1, p.2); } if bad(q.2) { kept(c + 2, q.0, q.1, q.2); } if bad(r.2) { kept(c + 4, r.0, r.1, r.2); } if bad(s.2) { kept(c + 6, s.0, s.1, s.2); } }
        c += 8; }
    while c < natot { let p = lane(c); if bad(p.2) { kept(c, p.0, p.1, p.2); } c += 2; }
    (kc, nbig)
}
// bandscan27: the per-pair stages of a flat batch as own functions (as fflat: the constants stay in registers instead of main's frame).
// pflat = the prep loop of bandscan22..26: the constants of every pair of the batch (PW record for wflat, in the bandscan27 layout noted
// at PW; kf, vfq, vhz, ridx, i << 32 by tag for sflat / fflat, same formulas and stores as before); it returns the number of bitmap words
// of the batch.  sflat = the f2 loop (exact 16-prime test with flags of the same-side list, survivors with their flags to fb / flp) and
// the fb pre-test loop (bandscan15 lane code, constants by tag), same operations per entry and per lane, same order of sv; it returns
// (nf, cout, kc).  cout (PF out / SAMEPF out) is summed in the fb loop over the survivors instead of over all f2 entries: an entry with
// pb = 0 added outp[0] = 0.  No rule is added or changed.
struct PC { wb: *const WR, c1p: *const u8, q1p: *const u8, h1p: *const u8, pp1: *const u64, rowpat: *const u8, bm: *const u64, pwp: *mut PW, kfp: *mut u64, vfqp: *mut u8, vhzp: *mut u8, rxp: *mut usize, ihp: *mut u64,
    vqvb: std::arch::aarch64::uint8x16_t, vhvb: std::arch::aarch64::uint8x16_t, vpv: std::arch::aarch64::uint8x16_t, cvb: u8, dbv: u64, cofv: std::arch::aarch64::uint8x16_t, xmv: std::arch::aarch64::uint8x16_t }
#[inline(never)]
unsafe fn pflat(x: &PC, wn: usize) -> usize {
    use std::arch::aarch64::*; let (wb, c1p, q1p, h1p, pp1, rowpat, bm, pwp, kfp, vfqp, vhzp, rxp, ihp) = (x.wb, x.c1p, x.q1p, x.h1p, x.pp1, x.rowpat, x.bm, x.pwp, x.kfp, x.vfqp, x.vhzp, x.rxp, x.ihp);
    let (vqvb, vhvb, vpv, cvb, dbv, cofv, xmv) = (x.vqvb, x.vhvb, x.vpv, x.cvb, x.dbv, x.cofv, x.xmv); let mut tw = 0usize;
    for r in 0..wn { let rec = *wb.add(r); let (ii, jl, jh) = (rec.i as usize, rec.jlo as usize, rec.jhi as usize);
        let c1i = *c1p.add(ii); let ridx = (((c1i ^ cvb) & 0x18) | ((c1i.wrapping_add(cvb)) & 7)) as usize * 16;
        let vfq = { let s = vaddq_u8(vld1q_u8(q1p.add(16 * ii)), vqvb); let m = vminq_u8(s, vsubq_u8(s, vpv)); vandq_u8(vsubq_u8(vpv, m), vtstq_u8(m, m)) };
        let vhz = vorrq_u8(vld1q_u8(h1p.add(16 * ii)), vhvb);
        let hzl = vgetq_lane_u64::<0>(vreinterpretq_u64_u8(vhz));
        let rpp = rowpat.add((ridx / 16) * 3);
        let (w0, w1) = (jl >> 6, (jh - 1) >> 6); let pb0 = bm.add(w0 * WS);
        let d = &mut *pwp.add(r);
        d.pb = pb0; vst1q_u8(d.of.as_mut_ptr(), vaddq_u8(vandq_u8(vfq, xmv), cofv)); d.of[8] = *rpp; d.of[9] = *rpp.add(1); d.of[10] = *rpp.add(2);
        d.hz = hzl;
        d.mfirst = !0u64 << (jl & 63); d.mlast = !0u64 >> (63 - ((jh - 1) & 63)); d.nw = w1 - w0 + 1; d.base = ((w0 << 6) | (r << TSH)) as u64; tw += w1 - w0 + 1;
        *kfp.add(2 * r) = dbv.wrapping_sub(*pp1.add(2 * ii)); *kfp.add(2 * r + 1) = *pp1.add(2 * ii + 1);
        vst1q_u8(vfqp.add(16 * r), vfq); vst1q_u8(vhzp.add(16 * r), vhz); *rxp.add(r) = ridx; *ihp.add(r) = (ii as u64) << 32; }
    tw
}
struct SF { q2p: *const u8, vfqp: *const u8, vhzp: *const u8, rxp: *const usize, c2p: *const u8, accp: *const u8, tblp: *const u8, outp: *const u64, kfp: *const u64, pp2: *const u64, ihp: *const u64, g: f64, p80: f64, c21: f64, r1f: f64, sgf: f64, dl: f64 }
#[inline(never)]
unsafe fn sflat(x: &SF, f2: *const u32, n2tot: usize, fb: *mut u32, flp: *mut u8, svp: *mut u64, mut kc: usize) -> (usize, u64, usize) {
    use std::arch::aarch64::*; let (q2p, vfqp, vhzp, rxp, c2p, accp, tblp, outp, kfp, pp2, ihp) = (x.q2p, x.vfqp, x.vhzp, x.rxp, x.c2p, x.accp, x.tblp, x.outp, x.kfp, x.pp2, x.ihp);
    let one = vdupq_n_u8(1); let (mut nf, mut cout) = (0usize, 0u64);
    // list f2: exact 16-prime test with flags, as in the per-pair loop; survivors (with tag) to fb
    for c in 0..n2tot { let e = *f2.add(c); let j = (e & JM) as usize; let tg = (e >> TSH) as usize;
        let mq = vceqq_u8(vld1q_u8(q2p.add(16 * j)), vld1q_u8(vfqp.add(16 * tg)));
        let val = vsraq_n_u8(vandq_u8(mq, one), vbicq_u8(vld1q_u8(vhzp.add(16 * tg)), mq), 2);
        let s = vaddlvq_u8(val) as usize;
        let ev = *accp.add(*rxp.add(tg) + *c2p.add(j) as usize) as u64;
        let pb = (ev & 7) & (*tblp.add(s) as u64);
        *fb.add(nf) = e; *flp.add(nf) = pb as u8; nf += (pb != 0) as usize; }
    // list fb: bandscan15 pre-test, the per-pair loop with the constants of each lane fetched by its tag
    if nf != 0 { *fb.add(nf) = *fb.add(nf - 1); *flp.add(nf) = 0; let mut c = 0usize;
        let (vg, vp80, vc21, vr1f, vsgf, vdl) = (vdupq_n_f64(x.g), vdupq_n_f64(x.p80), vdupq_n_f64(x.c21), vdupq_n_f64(x.r1f), vdupq_n_f64(x.sgf), vdupq_n_f64(x.dl));
        let (vone, vc6, vlo, vhi, ve11, vz, v999) = (vdupq_n_f64(1.0), vdupq_n_f64(1.01e-6), vdupq_n_u64(1u64 << 50), vdupq_n_u64(1u64 << 62), vdupq_n_f64(1e-11), vdupq_n_f64(0.0), vdupq_n_f64(0.999e9));
        while c < nf { let (ea, eb) = (*fb.add(c), *fb.add(c + 1));
            let (ja, jb, ta, tb) = ((ea & JM) as usize, (eb & JM) as usize, (ea >> TSH) as usize, (eb >> TSH) as usize);
            let a0 = vld1q_u64(kfp.add(2 * ta)); let a1 = vld1q_u64(kfp.add(2 * tb));
            let b0 = vld1q_u64(pp2.add(2 * ja)); let b1 = vld1q_u64(pp2.add(2 * jb));
            let dh = vsubq_u64(vtrn1q_u64(a0, a1), vtrn1q_u64(b0, b1));
            let gs = vmulq_f64(vreinterpretq_f64_u64(vtrn2q_u64(a0, a1)), vreinterpretq_f64_u64(vtrn2q_u64(b0, b1)));
            let d1 = vmulq_f64(vcvtq_f64_u64(dh), vp80);
            let eps = vmulq_f64(d1, vaddq_f64(vc21, d1));
            let xf = vsubq_f64(vr1f, d1); let xp = vsubq_f64(vsgf, xf);
            let dz = vmulq_f64(gs, vg); let r = vmulq_f64(dz, dz);
            let nu = vfmaq_f64(vone, xp, r); let ny = vmulq_f64(vaddq_f64(xf, r), r);
            let sm = vdivq_f64(vminq_f64(nu, ny), vmulq_f64(r, eps));
            let fr = vabsq_f64(vsubq_f64(sm, vrndnq_f64(sm))); let thr = vfmaq_f64(vc6, sm, vdl);
            let ok = vandq_u64(vandq_u64(vandq_u64(vcgeq_u64(dh, vlo), vcltq_u64(dh, vhi)), vandq_u64(vcgtq_f64(eps, ve11), vcgtq_f64(xp, vz))), vandq_u64(vcltq_f64(sm, v999), vcgtq_f64(fr, thr)));
            let (m0, m1) = (vgetq_lane_u64::<0>(ok) & 1, vgetq_lane_u64::<1>(ok) & 1);
            let (fla, flc) = (*flp.add(c) as u64, *flp.add(c + 1) as u64);
            cout += *outp.add(fla as usize) + *outp.add(flc as usize); // bandscan27: cout summed over the survivors (outp[0] = 0 for the others and for the duplicate lane, flp[nf] = 0)
            *svp.add(kc) = *ihp.add(ta) | (fla << 28) | ja as u64; kc += (1 - (((fla == 1) as u64) & m0)) as usize;
            *svp.add(kc) = *ihp.add(tb) | (flc << 28) | jb as u64; kc += (((c + 1 < nf) as u64) & (1 - (((flc == 1) as u64) & m1))) as usize;
            c += 2; } }
    (nf, cout, kc)
}
// bandscan21 batch walk.  For the pairs (i, V), i = i0, i0 + 1, .., it computes the window [jlo, jhi) of S2 indices with u64 keys only and
// writes the pairs with a nonempty window to out (at most NB), adding all window sizes to hits.  Notation: thi = hi_b - k1[i],
// tlo = lo_b - k1[i], kp = key >> KSW, hbq = hi_b >> KSW, lbq = lo_b >> KSW (0 if lo_b <= 0), 0 < lo_b <= hi_b < 2^100.
// Fast path, only if kp1[i] < lbq (then kp1[i] is not saturated, tlo > 0, thi >= tlo > 0, so the pair is a visited one):
//   tpu = hbq - kp1[i] and tqu = lbq - kp1[i] satisfy tp := thi >> KSW in {tpu - 1, tpu}, tq := tlo >> KSW in {tqu - 1, tqu}, tpu >= tqu >= 1.
//   jh = wt[min(cell(tpu) + 1, ncell)]: every entry at index >= jh has kp2 > tpu >= tp, i.e. key >= (tp + 1) 2^KSW > thi.  Then jh is
//   lowered by the number of the four entries below it with kp2 > tpu (kp2 is nondecreasing: these are the top ones, and they are > thi too).
//   If now kp2[jh - 1] < tpu - 1 <= tp, the entry jh - 1 and all below have key < tp 2^KSW <= thi, so jh = #{j: k2[j] <= thi}, the
//   exact window top of the reference walk.  The same steps with tqu give jl with: index >= jl => kp2 > tqu >= tq => key >= (tq + 1) 2^KSW
//   > tlo, and index < jl => kp2 < tqu - 1 <= tq => key < tq 2^KSW <= tlo; so jl = #{j: k2[j] < tlo}, the exact window bottom.
// Every other case (jh < 4, four steps not enough, a possible tie kp2[jh - 1] >= tpu - 1, kp1[i] >= lbq which covers tlo <= 0 and thi < 0)
// returns status 3 with i unchanged and the caller runs the exact reference walk for that pair.  Status 1: jh < bfloor (jh is exact
// there, the pair is blocked as in the reference, checked before jl as in the reference); 2: i = n1l (kp1[n1l] = u64::MAX >= lbq);
// 0: buffer full.  A pair with an empty window is not written (the reference does nothing for it), and the empty-run skip (note at fsk)
// then advances i with jhi = jh, which is exact and >= bfloor here.  cfg tiew (test builds): every third pair takes status 3.
const KSW: u32 = 36; const NB: usize = 64;
#[repr(C)] #[derive(Clone, Copy)] struct WR { i: u32, jlo: u32, jhi: u32 }
struct WC { kp1: *const u64, kp2: *const u64, wt: *const u32, s1k: *const u128, kl2: *const u64, hbq: u64, lbq: u64, wsh: u32, ncell: u64, bfloor: usize, n1l: usize, n2l: usize, fsk: bool, skchk: bool, lo_b: i128, hi_b: i128 }
#[inline(never)] #[cold]
unsafe fn skaudit(c: &WC, a: usize, b: usize, jh: usize, sk: &mut [u64; 4]) {
    let k2 = |j: usize| -> i128 { ((*c.kl2.add(4 * j) as u128) | (((*c.kl2.add(4 * j + 1) & 0xfffffffff) as u128) << 64)) as i128 };
    for ii in a..b { let a1 = *c.s1k.add(ii) as i128; let (thi, tlo) = (c.hi_b - a1, c.lo_b - a1); sk[2] += 1;
        if !(ii < c.n1l && jh >= 1 && tlo > 0 && tlo <= thi && k2(jh - 1) < tlo && (jh == c.n2l || k2(jh) > thi)) { sk[3] += 1; } }
}
#[inline(never)]
unsafe fn walkb(c: &WC, mut i: usize, out: *mut WR, hits: &mut u64, sk: &mut [u64; 4]) -> (usize, usize, u32) {
    let (kp1, kp2, wt, hbq, lbq, wsh, ncell, bfloor) = (c.kp1, c.kp2, c.wt, c.hbq, c.lbq, c.wsh, c.ncell, c.bfloor);
    let mut n = 0usize; let mut h = 0u64; let st: u32;
    loop {
        let k1 = *kp1.add(i);
        if k1 >= lbq || (cfg!(tiew) && i % 3 == 0) { st = if i >= c.n1l { 2 } else { 3 }; break; }
        let (tpu, tqu) = (hbq - k1, lbq - k1);
        let mut jh = *wt.add(((tpu >> wsh) + 1).min(ncell) as usize) as usize;
        let mut jl = *wt.add(((tqu >> wsh) + 1).min(ncell) as usize) as usize;
        if jl < 4 { st = 3; break; } // jh >= jl (wt is nondecreasing, tpu >= tqu)
        let p = kp2.add(jh); jh -= (*p.sub(1) > tpu) as usize + (*p.sub(2) > tpu) as usize + (*p.sub(3) > tpu) as usize + (*p.sub(4) > tpu) as usize;
        if jh == 0 || *kp2.add(jh - 1) >= tpu - 1 { st = 3; break; }
        if jh < bfloor { st = 1; break; }
        let p = kp2.add(jl); jl -= (*p.sub(1) > tqu) as usize + (*p.sub(2) > tqu) as usize + (*p.sub(3) > tqu) as usize + (*p.sub(4) > tqu) as usize;
        if jl == 0 || *kp2.add(jl - 1) >= tqu - 1 { st = 3; break; }
        let nwin = jh - jl; h += nwin as u64;
        if nwin == 0 { let i0 = i; i += 1;
            if c.fsk { let aq = lbq.saturating_sub(*kp2.add(jh - 1)).saturating_sub(1); while *kp1.add(i) < aq { i += 1; }
                sk[0] += 1; sk[1] += (i - i0 - 1) as u64; if c.skchk { skaudit(c, i0 + 1, i, jh, sk); } }
            continue; }
        *out.add(n) = WR { i: i as u32, jlo: jl as u32, jhi: jh as u32 }; n += 1; i += 1; if n == NB { st = 0; break; }
    }
    *hits += h; (i, n, st)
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
    let full = sampmod != 0;
    let tb0 = std::time::Instant::now(); let s1 = build(&w[..n1], &lnf[..n1], 0, full); let mut s2 = build(&w[n1..n1 + n2], &lnf[n1..n1 + n2], n1 as u32, full); let v = build(&w[n1 + n2..], &lnf[n1 + n2..], (n1 + n2) as u32, full);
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
    let t0 = std::time::Instant::now(); let mut printed = 0usize; let mut flagged = 0u64;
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
    const H8: u64 = 0x8080808080808080; const K8: u64 = 0x7f7f7f7f7f7f7f7f;
    let pvec: u128 = if pv { assert!(odd.len() >= 16 && odd[15] < 64 && n <= 60); (0..16).fold(0u128, |a, t| a | ((odd[t] as u128) << (8 * t))) } else { 0 };
    // bytewise (a + c) mod p for reduced inputs
    let addm = |a: u128, c: u128| -> u128 { let s = a + c; let d = (s | HI) - pvec; let ge = d & HI; let mge = ge | (ge - (ge >> 7)); (d & K7F & mge) | (s & !mge) };
    let ctab: Vec<Vec<u128>> = if pv { let contrib: Vec<u128> = (0..n).map(|z| (0..16).fold(0u128, |a, t| { let p = odd[t]; let s = (ivt[t][z] + if z == pidx[t] { p - tp[t] } else { 0 }) % p; a | ((s as u128) << (8 * t)) })).collect();
        (0..6).map(|c| { let mut t = vec![0u128; 1024]; for s in 1..1024usize { let z = c * 10 + s.trailing_zeros() as usize; t[s] = if z < n { addm(t[s & (s - 1)], contrib[z]) } else { t[s & (s - 1)] }; } t }).collect() } else { vec![] };
    let pk16f = |m: &Vec<u64>| -> Vec<u128> { m.iter().map(|&x| { let mut a = ctab[0][(x & 1023) as usize]; for c in 1..6 { a = addm(a, ctab[c][((x >> (10 * c)) & 1023) as usize]); } a }).collect() };
    // bandscan30 (setup only): pk16n = pk16f with the bytewise (a + c) mod p in one NEON register: s = a + c (bytes < 2 p <= 126, no carry),
    // min(s, s - p) over unsigned bytes = s - p if s >= p, else s (then s - p wraps to >= 256 - 63 > s): the value of addm for reduced
    // inputs (the form already used for forb in bandscan20).  Same table entries in the same order (chunk 0, then 1..5); a u128 is stored
    // little endian, so byte t of the register is the residue at odd[t].  Checked as before against pk16 on every 61st entry (below), and
    // in a cfg diag build on EVERY entry against pk16f.
    let pk16n = |m: &Vec<u64>| -> Vec<u128> { let mut o = vec![0u128; m.len()]; let pvb = pvec.to_le_bytes();
        unsafe { use std::arch::aarch64::*; let vp = vld1q_u8(pvb.as_ptr()); let op = o.as_mut_ptr() as *mut u8; let tp_: Vec<*const u8> = ctab.iter().map(|t| t.as_ptr() as *const u8).collect(); assert!(tp_.len() == 6);
            for (e, &x) in m.iter().enumerate() { let mut a = vld1q_u8(tp_[0].add(16 * (x & 1023) as usize));
                for c in 1..6 { let s = vaddq_u8(a, vld1q_u8(tp_[c].add(16 * ((x >> (10 * c)) & 1023) as usize))); a = vminq_u8(s, vsubq_u8(s, vp)); }
                vst1q_u8(op.add(16 * e), a); } } o };
    let (q1, q2, qv) = if pv { (pk16n(&s1.m), pk16n(&s2.m), pk16n(&v.m)) } else { (vec![], vec![], vec![]) };
    if cfg!(diag) && pv { assert!(q1 == pk16f(&s1.m) && q2 == pk16f(&s2.m) && qv == pk16f(&v.m), "bandscan30: pk16n differs from pk16f"); }
    if pv { for e in (0..q2.len()).step_by(61) { assert!(q2[e] == pk16(&vec![s2.m[e]])[0], "pk16f"); } for e in (0..q1.len()).step_by(61) { assert!(q1[e] == pk16(&vec![s1.m[e]])[0], "pk16f"); } for e in (0..qv.len()).step_by(61) { assert!(qv[e] == pk16(&vec![v.m[e]])[0], "pk16f"); } }
    let forb = |a: u128, c: u128| -> u128 { let mut f = 0u128; for t in 0..16 { let p = odd[t]; let s = (((a >> (8 * t)) & 255) + ((c >> (8 * t)) & 255)) as u64 % p; f |= (((p - s) % p) as u128) << (8 * t); } f };
    const LO: u128 = 0x01010101010101010101010101010101; const HI: u128 = 0x80808080808080808080808080808080; const K7F: u128 = 0x7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f;
    let hzf = |m: &Vec<u64>| -> Vec<u128> { m.iter().map(|&mm_| { let mut h = 0u128; for t in 0..16 { if (mm_ >> pidx[t]) & 1 == 1 { h |= 0x80u128 << (8 * t); } } h }).collect() };
    let (h1, h2, hv) = if pv { (hzf(&s1.m), if (0..16).all(|t| pidx[t] < n1) { vec![] } else { hzf(&s2.m) }, hzf(&v.m)) } else { (vec![], vec![], vec![]) };
    let mut acc = vec![0u8; 32 * 16];
    for ci in 0..32usize { for cj in 0..16usize {
        let has2 = (ci >> 4) as u8; let cpar = (((ci >> 3) ^ (cj >> 3)) & 1) as u8; let s8 = ((ci + cj) & 7) as u64; let s4 = s8 & 3;
        let opp = nofilter || if tcls == 2 { if has2 == 1 { cpar == 0 } else { cpar == 1 } }
                  else if has2 == 1 { cpar == 0 && s4 == ((sw8 + tcl_val + 2) & 3) } else { cpar == 1 && s4 == ((6 - tcl_val) & 3) };
        let sa_b = nofilter || (if has2 == 1 { cpar == 1 && ((sw8 + 8 - s8) & 7) == 2 } else { cpar == 0 && ((s4 + usum4) & 3) == 2 });
        let sb_b = nofilter || (if has2 == 0 { cpar == 0 && s8 == 2 } else { cpar == 1 && ((sw8 + 8 - s8 + usum4) & 3) == 2 });
        acc[ci * 16 + cj] = (opp as u8) | ((sa_b as u8) << 1) | ((sb_b as u8) << 2); } }
    let forb2 = |a: u128, c: u128| -> u128 { let smod = addm(a, c); let f = pvec - smod; let z = !(smod + K7F) & HI; let mz = z | (z - (z >> 7)); f & !mz };
    if pv { let mut st = 0x9e3779b97f4a7c15u64; for _ in 0..300_000 { st ^= st << 13; st ^= st >> 7; st ^= st << 17; let a = (st as usize) % q1.len(); let c = ((st >> 32) as usize) % qv.len();
        assert!(forb2(q1[a], qv[c]) == forb(q1[a], qv[c]), "forb2 mismatch"); } }
    #[derive(Clone, Copy)] #[repr(C)] struct R { ql: u64, qh: u64, hl: u64, hh: u64 }
    let rec: Vec<R> = vec![];
    // bandscan11: truncated walk keys (exact fallback on ties) and one 32-byte record (k, mask, l) per S2 entry for the float stage
    #[derive(Clone, Copy)] #[repr(C, align(32))] struct P3 { w0: u64, w1: u64, w2: u64, w3: u64 }
    const KS: u32 = 36; assert!(xhi < (1u128 << 100) && s2.k.iter().all(|&k| k < (1u128 << 100)) && n2 <= 24);
    let kl2: Vec<P3> = (0..n2l).map(|j| { let l = s2.l[j] as u128; assert!(s2.m[j] >> n1 << n1 == s2.m[j] && (s2.m[j] >> n1) < (1 << 24)); P3 { w0: s2.k[j] as u64, w1: ((s2.k[j] >> 64) as u64) | ((s2.m[j] >> n1) << 40), w2: l as u64, w3: (l >> 64) as u64 } }).collect();
    let kp2: Vec<u64> = s2.k.iter().map(|&k| (k >> KS) as u64).collect();
    const CAP: usize = 64; assert!(n2l < (1 << 28) && s1.k.len() < (1usize << 32));
    use std::arch::aarch64::*;
    assert!(n2l <= (1 << 24));
    if pv { let pvb = pvec.to_le_bytes(); let mut st = 0x9e3779b97f4a7c15u64; for _ in 0..300_000 { st ^= st << 13; st ^= st >> 7; st ^= st << 17; let a = (st as usize) % q1.len(); let c = ((st >> 32) as usize) % qv.len();
        let want = forb2(q1[a], qv[c]).to_le_bytes(); let mut got = [0u8; 16];
        unsafe { let vpv = vld1q_u8(pvb.as_ptr()); let s = vaddq_u8(vld1q_u8((q1.as_ptr() as *const u8).add(16 * a)), vld1q_u8((qv.as_ptr() as *const u8).add(16 * c))); let m = vminq_u8(s, vsubq_u8(s, vpv)); vst1q_u8(got.as_mut_ptr(), vandq_u8(vsubq_u8(vpv, m), vtstq_u8(m, m))); }
        assert!(got == want, "bandscan20: NEON forb differs"); } }
    // per byte: matched -> 1, unmatched with p in Z -> 32, unmatched with p not in Z -> 0; s = n1 + 32 n2 decodes to (opp, sameA, sameB) admissibility
    let tbl: Vec<u8> = (0..1024usize).map(|s| { let (c1_, c2_) = (s & 31, s >> 5); ((c1_ == 0) as u8) | (((c2_ == 0) as u8) << 1) | (((c1_ + c2_ == 16) as u8) << 2) }).collect();
    let acc64: Vec<u64> = acc.iter().map(|&f| { let f = f as u64; f | ((f & 1) << 24) | ((((f & 6) != 0) as u64) << 46) }).collect();
    let outt: Vec<u64> = (0..8u64).map(|p| (p & 1) | ((((p & 6) != 0) as u64) << 32)).collect();
    let mut sv: Vec<u64> = vec![0u64; CAP + n2l + 1]; let mut fbuf: Vec<u32> = vec![0u32; n2l + 64]; let mut fbuf2: Vec<u32> = vec![0u32; n2l + 72]; let mut flb: Vec<u8> = vec![0u8; n2l + 64];
    static BW: [u8; 16] = [1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128];
    let mut t8 = vec![0u8; 4096]; let mut pc8 = vec![0u8; 256]; for m in 0..256usize { let mut c = 0; for b in 0..8 { if (m >> b) & 1 == 1 { t8[8 * m + c] = b as u8; t8[2048 + 8 * m + c] = 8 + b as u8; c += 1; } } pc8[m] = c as u8; }
    let kmax2: i128 = if n2l > 0 { s2.k[n2l - 1] as i128 } else { 0 };
    // ---- bandscan9: opposite-side pre-test.  s~ = min(xp + rho~, xf + 1/rho~)/eps with rho~ = prod(W)/prod(Z)^2 from f64 products (no exp);
    // eps, xf, xp are the SAME f64 values as in the reference path.  |s~ - sm_ref| <= dl0 * s (see report); a survivor is dropped only if
    // eps > 0, s~ < 0.999e9 (so not big), tol bound < 0.2 (so not NOFLOAT) and dist(s~, Z) > dl s~ + 1.01e-28/eps^2 (so not floatpass).
    let prechk = std::env::var("PRECHK").is_ok();
    // bandscan14: products by 10-bit chunks (each product has no more roundings than the bit-by-bit loop it replaces; empty chunks multiply by 1.0 exactly)
    let gtab: Vec<Vec<f64>> = (0..6).map(|c| { let mut t = vec![1.0f64; 1024]; for s in 1..1024usize { let z = c * 10 + s.trailing_zeros() as usize; t[s] = if z < n { t[s & (s - 1)] * w[z] as f64 } else { t[s & (s - 1)] }; } t }).collect();
    let gprod = |m: &Vec<u64>| -> Vec<f64> { m.iter().map(|&x| { let mut g = gtab[0][(x & 1023) as usize]; for c in 1..6 { g *= gtab[c][((x >> (10 * c)) & 1023) as usize]; } g }).collect() };
    let (g1, g2, gv) = (gprod(&s1.m), gprod(&s2.m), gprod(&v.m));
    // bandscan20 memory trim (env NOTRIM=1: off): the tiled scan reads S2 through kl2 (k, mask, l), kp2, q2, p2, c2 and the bitmaps only
    if !full && std::env::var("NOTRIM").is_err() { s2.m = Vec::new(); s2.l = Vec::new(); s2.pc = Vec::new(); s2.s8 = Vec::new(); }
    let dtot: f64 = w.iter().fold(1.0, |a, &p| a * p as f64); let idtot = 1.0 / dtot;
    let mut eln = 0f64; let mut lnok = true; for i in 0..n { let d = (fci(lnf[i]) * isc - (w[i] as f64).ln()).abs(); if !(d < 1e-12) { lnok = false; } eln += d + 2e-15; }
    // dl: bound on |s~ - sm_ref|/s (doubled) + the 1e-14 of tol.  eln: ln table vs f64 ln; 2.3e-16 |ltot|: rounding of lr; 2.5e-14: f64 products
    // (<= 181 roundings) and exp; 2e-15: xf, xp, eps recomputed from d1 = r1 - x (a few ulp each; needs x close to r1, r1 < r2).
    let dl = 2.0 * (eln + (fci(ltot) * isc).abs() * 2.3e-16 + 2.5e-14 + 1.2e-14) + 1.01e-14; let qsh: u32 = if r1 > xlo { (128 - (r1 - xlo).leading_zeros()).saturating_sub(62).max(20) } else { 20 }; let p80 = (2f64).powi(qsh as i32 - 100);
    let (r1f, c21) = (fcv(r1) * isc, if r2 > r1 { fcv(r2 - r1) * isc } else { 0.0 });
    // bandscan10: dh' = floor(r1/2^20) - sum floor(k/2^20) (wrapping u64) is within 3 of (r1 - x)/2^20 in [0, 2^64); accepted only in [2^50, 2^62)
    let fast0 = lnok && r2 > r1 && xlo > r1 / 2 && xlo < r1 && xhi <= r1 && r1 - xlo < (1u128 << 100) && n <= 60;
    let r1q = (r1 >> qsh) as u64; let sqid = idtot.sqrt(); let mut vmis = 0u64;
    let p1: Vec<[u64; 2]> = (0..s1.k.len()).map(|i| [(s1.k[i] >> qsh) as u64, g1[i].to_bits()]).collect();
    let p2: Vec<[u64; 2]> = (0..n2l).map(|j| [(s2.k[j] >> qsh) as u64, g2[j].to_bits()]).collect();
    let kqv: Vec<u64> = v.k.iter().map(|&k| (k >> qsh) as u64).collect(); drop(g1); drop(g2);
    if !full && std::env::var("NOTRIM").is_err() { s2.k = Vec::new(); }
    let predrop_env = std::env::var("PREDROP").ok().map(|s| s.parse::<u32>().unwrap()).unwrap_or(0); let fast = fast0 && maxp == 0 && std::env::var("NOFAST").is_err() && predrop_env != 2;
    let (mut prej, mut pchk, mut viol, mut nrej, mut ntest, mut maxrd) = (false, 0u64, 0u64, 0u64, 0u64, 0f64);
    eprintln!("FAST {} lnok {} dl {:.3e} qsh {}", fast, lnok, dl, qsh);
    // ---- bandscan9: bytewise prefilter (2-adic class and residues at 3,5,7,11,13) over 16 S2 entries at a time; exact test only on flagged entries
    let n1len = s1.k.len(); let np = n2l + 32;
    if pv {
        assert!((0..16).all(|t| pidx[t] < n1), "bandscan9: the 16 filter primes must lie in S1");
        assert!(h2.iter().all(|&h| h == 0) && hv.iter().all(|&h| h == 0), "bandscan9: h2, hv must vanish");
        assert!(odd[0] == 3 && odd[1] == 5 && odd[2] == 7 && odd[3] == 11 && odd[4] == 13);
        for i in 0..n1len { let q = q1[i].to_le_bytes(); assert!(q[0] < 3 && q[1] < 5 && q[2] < 7 && q[3] < 11 && q[4] < 13 && c1[i] < 32); }
    }
    // bandscan15 bitmaps (one bit per S2 entry, words interleaved: CW class patterns, PW = 3+5+7+11+13 residue values, per 64 entries)
    let nw2 = n2l / 64 + 2;
    let mut pats: Vec<u16> = vec![0]; let mut rowpat = vec![0u8; 32 * 3];
    for row in 0..32 { for kind in 0..3 { let mut s = 0u16; for c in 0..16 { if (acc[row * 16 + c] >> kind) & 1 == 1 { s |= 1 << c; } }
        let id = match pats.iter().position(|&x| x == s) { Some(p) => p, None => { pats.push(s); pats.len() - 1 } }; rowpat[row * 3 + kind] = id as u8; } }
    const POFF: [usize; 5] = [0, 3, 8, 15, 26];
    let mut bm = vec![0u64; if pv { nw2 * WS } else { WS }];
    if pv { assert!(pats.len() <= CW, "bandscan15: more than {} class patterns", CW);
        let cpm: Vec<Vec<usize>> = (0..16).map(|c| (0..pats.len()).filter(|&p| (pats[p] >> c) & 1 == 1).collect()).collect();
        for j in 0..n2l { let bit = 1u64 << (j & 63); let wj = j >> 6; let q = q2[j].to_le_bytes(); assert!(q[0] < 3 && q[1] < 5 && q[2] < 7 && q[3] < 11 && q[4] < 13 && c2[j] < 16);
            for &p in cpm[c2[j] as usize].iter() { bm[wj * WS + p] |= bit; } for t in 0..5 { bm[wj * WS + CW + POFF[t] + q[t] as usize] |= bit; } for k in 0..NXP { assert!(odd[5 + k] as usize == XPR[k] && (q[5 + k] as usize) < XPR[k]); bm[wj * WS + XOFF[k] + q[5 + k] as usize] |= bit; } } }
    let ppre = fast && pv && !prechk;
    // ---- bandscan16 (pdir): the opposite-only candidates that pass the 16-prime test are collected in their own list (fa, all with flag 1)
    // and pre-tested by a leaner loop (macro ftest); the sa | sb survivors keep the bandscan15 list and loop.  NODIR=1: bandscan15 path.
    // (Pre-testing BEFORE the 16-prime test was measured: fewer instructions, more time; see GATE.md and b16_floatfirst.rs.)
    // The f64 operations per lane are those of bandscan10/15 bit for bit; two of its six conditions are replaced by equivalent ones:
    // (a) xp > 0 always holds when sgf > r1f: d1 >= 0, so xf = fl(r1f - d1) <= r1f < sgf (rounding is monotone, r1f is a double), and the
    //     rounded difference of two distinct doubles keeps its sign, so xp = fl(sgf - xf) > 0.  pdir requires sgf > r1f.
    // (b) E(dh) = fl(d1 fl(c21 + d1)), d1 = fl(dh) p80, is nondecreasing in dh (conversion, the exact scaling by a power of two, the sum
    //     with c21 >= 0 and the product of nonnegative nondecreasing factors are monotone under round to nearest).  So
    //     {dh in [2^50, 2^62): E(dh) > 1e-11} = [dhe0, 2^62) with dhe0 found by bisection and checked at its boundary, and
    //     "dh >= 2^50 and dh < 2^62 and eps > 1e-11"  <=>  (dh - dhe0) mod 2^64 < 2^62 - dhe0.
    let efn = |dh: u64| -> f64 { let d1 = dh as f64 * p80; d1 * (c21 + d1) };
    let (mut elo, mut ehi) = (1u64 << 50, 1u64 << 62); while elo < ehi { let mid = elo + (ehi - elo) / 2; if efn(mid) > 1e-11 { ehi = mid; } else { elo = mid + 1; } }
    let dhe0 = elo; assert!(dhe0 == (1u64 << 62) || efn(dhe0) > 1e-11); assert!(dhe0 == (1u64 << 50) || !(efn(dhe0 - 1) > 1e-11)); assert!(c21 >= 0.0 && p80 > 0.0);
    let pdir = ppre && sgf > r1f && std::env::var("NODIR").is_err();
    eprintln!("PDIR {} dhe0 {}", pdir, dhe0);
    // bandscan16, certain-big rule (pbig, env NOBIG=1 turns it off): an opposite-only candidate with 1.001e9 < s~ < 1e11, eps > 1e-11 and
    // dist(s~, Z) > dl s~ + 1.01e-6 is dropped by the pre-test and counted in "big".  Same argument as for s~ < 0.999e9, which is scale free:
    // |s~ - sm_ref| <= E s with dl = 2 E + 1.01e-14, so (1) sm_ref >= s~ (1 - 1e-12) > 1e9: the reference counts it in big, exactly once;
    // (2) tol_ref = 1e-14 sm_ref + 1e-28/eps^2 < 1.01e-3 + 1e-6 < 0.25: not NOFLOAT; (3) dist(sm_ref, Z) >= dist(s~, Z) - E s
    // > 1.01e-6 + 1.01e-14 s~ + E (2 s~ - s) >= 1e-28/eps^2 + 1e-14 sm_ref = tol_ref: not floatpass (s~ < 2^53, so fr = dist(s~, Z) exactly).
    // Flag 1 means no same-side test, so the reference does nothing else with such an entry (opp_ok counts it either way).
    let pbig = pdir && std::env::var("NOBIG").is_err(); let bigchk = pbig && std::env::var("BIGCHK").is_ok(); let (mut bchk, mut bviol) = (0u64, 0u64);
    // self-check of the fused forms used in ftest (see there): same bits as d1 (c21 + d1) and r1f - d1 on 200000 random dh of every size
    { assert!(p80 * p80 > 1e-200 && (c21 == 0.0 || c21 * p80 > 1e-250)); let mut st = 0x9e3779b97f4a7c15u64;
      for _ in 0..200_000 { st ^= st << 13; st ^= st >> 7; st ^= st << 17; let dh = st >> (st & 31); let dhf = dh as f64; let d1 = dhf * p80;
        let (e0, x0) = (d1 * (c21 + d1), r1f - d1); let (e1, x1) = (dhf * dhf.mul_add(p80 * p80, c21 * p80), (-dhf).mul_add(p80, r1f));
        assert!(e0.to_bits() == e1.to_bits() && x0.to_bits() == x1.to_bits(), "bandscan16: fused form differs"); } }
    // bandscan15 walk table: wt[c] = number of S2 entries with (kp2 >> wsh) < c.  Every entry at index >= wt[min(cell(t) + 1, ncell)] has kp2 > t,
    // so the two exact walk loops started there end at the same jhi / jlo as when started from the previous position.
    let wtab = n2l > 0 && std::env::var("NOWTAB").is_err();
    let kpmax = if n2l > 0 { kp2[n2l - 1] } else { 0 }; let wsh: u32 = (64 - kpmax.leading_zeros()).saturating_sub(n2 as u32 + 1); let ncell = (kpmax >> wsh) as usize + 1;
    // bandscan30 (setup only): the same table by counting.  cell(j) = kp2[j] >> wsh <= ncell - 1 (kp2[j] <= kpmax: kp2 is nondecreasing,
    // asserted below with kp1; a larger cell would be an index panic here, not a wrong table).  First wt[c + 1] = #{j: cell(j) = c}, then the
    // running sum: wt[c] = #{j: cell(j) < c}, which is what the bandscan15 loop (kept under cfg diag as the check) computed for a
    // nondecreasing kp2.  n2l <= 2^24, so the u32 sums are exact.
    let mut wt = vec![0u32; ncell + 1]; for j in 0..n2l { wt[(kp2[j] >> wsh) as usize + 1] += 1; } { let mut s = 0u32; for c in 0..=ncell { s += wt[c]; wt[c] = s; } }
    #[cfg(diag)] { let mut j = 0usize; for c in 0..=ncell { while j < n2l && ((kp2[j] >> wsh) as usize) < c { j += 1; } assert!(wt[c] == j as u32, "bandscan30: wt differs"); } }
    eprintln!("SETUP secs {:.3}", tb0.elapsed().as_secs_f64());
    // ---- bandscan14 stage B (env PREDROP: 0 off (default), 1 on, 2 audit = no drop, marks and tallies): class-level rho-aware window.
    // A hit with x < xcut (so eps > ECUT (1+1e-5)/T*) whose S2 class (ln D2 in [2c, 2c+2)) is not special for t = floor(4 l1) + floor(4 lv)
    // is dropped: for every ln D in [t/4 + 2c, (t+2)/4 + 2c + 2) the smaller tail is <= T* in all three modes (opposite, same side A, B).
    drop(h2); let tstar: f64 = std::env::var("TSTAR").ok().map(|s| s.parse().unwrap()).unwrap_or(3e7);
    let pdsmod: u64 = std::env::var("PDSMOD").ok().map(|s| s.parse().unwrap()).unwrap_or(0);
    const ECUT: f64 = 1.04;
    let bok = predrop_env != 0 && !nofilter && pv && sampmod == 0 && r2 > r1 && xlo < r1 && xhi <= r1;
    if predrop_env != 0 { assert!(bok, "PREDROP needs the real filter path"); assert!((emax * tstar / (2.0206 * 1.01) - 1.0).abs() < 0.02, "TSTAR does not match the window"); }
    let (bfast, baud) = (bok && predrop_env == 1, bok && predrop_env == 2);
    // bandscan20 float-first (env NOFF=1 turns it off; off with stage B, NODIR, PRECHK): the opposite-only candidates of the bitmap stage go
    // to the pre-test BEFORE the exact 16-prime test, which is then applied only to the lanes the pre-test does not drop.  Sound: a
    // candidate dropped by the pre-test either fails the 16-prime test (the reference discards it) or passes it and is inert by the
    // pre-test argument (bandscan9/16); a lane is kept, or counted in big, only if it also passes the 16-prime test, as in the reference.
    // Diagnostics: the dropped candidates that fail the 16-prime test are counted in opp_ok instead of skipped and PF out is not counted;
    // a build with --cfg diag recounts them and prints the bandscan19 values of all counters (and PF in, SAMEPF in).
    let pff = pdir && !bfast && std::env::var("NOFF").is_err(); eprintln!("FLOATFIRST {} DIAG {}", pff, cfg!(diag));
    let u1: Vec<u16> = if bok { s1.l.iter().map(|&l| (l >> (SC - 2)) as u16).collect() } else { vec![0] }; let uv: Vec<u16> = if bok { v.l.iter().map(|&l| (l >> (SC - 2)) as u16).collect() } else { vec![0; v.k.len()] };
    let mut cl2 = vec![0u8; if bok { np } else { 0 }]; for j in 0..(if bok { n2l } else { 0 }) { let l2 = ((kl2[j].w2 as u128) | ((kl2[j].w3 as u128) << 64)) as i128; let c = (l2 >> (SC + 1)) as u64; assert!(c < 64, "stage B: ln D2 >= 128"); cl2[j] = (c & 63) as u8; }
    let nt = *u1.iter().max().unwrap() as usize + *uv.iter().max().unwrap() as usize + 1;
    let ltf = fci(ltot) * isc; let bmax = fcv(sg - xlo) * isc; let amax = fcv(r1) * isc; let (ga, gb) = (ECUT - bmax - 1e-6, ECUT - amax - 1e-6);
    let mut ctab_b = vec![0xffu8; if bok { nt * 64 } else { 64 }];
    let mut xcut_i: i128 = 0;
    if bok { assert!(ga > 0.01 && gb > 0.01);
        let bands = [(ga.ln(), -gb.ln()), (lna - 0.01, (tstar * tstar / ga).ln() + 0.01), (-(tstar * tstar / gb).ln() - 0.01, lnb + 0.01)];
        for t in 0..nt { for c in 0..64usize { let dlo = 0.25 * t as f64 + 2.0 * c as f64 - 1e-6; let dhi = 0.25 * (t + 2) as f64 + 2.0 * (c + 1) as f64 + 1e-6;
            let (rlo, rhi) = (ltf - 2.0 * dhi, ltf - 2.0 * dlo); let sp = bands.iter().any(|&(p, q)| rlo <= q && rhi >= p); ctab_b[t * 64 + c] = if sp { 0xff } else { 0 }; } }
        let d = fcv(r2 - r1) * isc; let ep = ECUT * (1.0 + 1e-5) / tstar; let tt = 2.0 * ep / (d + (d * d + 4.0 * ep).sqrt());
        let xc = r1 - ((tt * sc) as u128).min(r1 - xlo); xcut_i = xc as i128; }
    let (mut predrop_n, mut clsviol, mut pmark, mut pmask, mut prng) = (0u64, 0u64, false, 0u64, 0x243f6a8885a308d3u64);
    let (mut dlt, mut snap, mut dfl) = ([0u64; 16], [0u64; 16], [0u64; 8]);
    eprintln!("STAGEB mode {} tstar {:e} nt {} xcut-xlo {:.4} of window", predrop_env, tstar, nt, if bok { (xcut_i - xlo as i128) as f64 / (r1 - xlo) as f64 } else { 0.0 });
    #[allow(unused_mut, unused_variables)] let (mut st_w, mut st_wu, mut st_it, mut st_pr, mut st_pru) = (0u64, 0u64, 0u64, 0u64, 0u64);
    // ---- bandscan19: S2-range tiling.  The V entries of the run are taken in groups of TG; for every group the S2 index range is cut in
    // blocks of TB entries, from the top down, and for every block each V entry of the group advances its own S1 walk over the pairs (i, V)
    // whose window top jhi lies in the block or above (jhi is nonincreasing in i, so these pairs are a prefix of what is left for that V).
    // The set of visited pairs, the window of each pair and all the work per pair are those of bandscan16; only the order of the pairs
    // (and so of the output lines) changes.  NOTILE=1 or a group of one: one block, i.e. exactly the bandscan16 order.
    let tg: usize = std::env::var("TG").ok().map(|s| s.parse().unwrap()).unwrap_or(32).max(1); let tblk: usize = std::env::var("TB").ok().map(|s| s.parse().unwrap()).unwrap_or(1024).max(64);
    // Order-dependent outputs (SAMP lines with 0 < maxp < max; the PDS sampling of the PREDROP=2 audit) keep the bandscan16 order.
    let notile = std::env::var("NOTILE").is_ok() || (maxp != 0 && maxp != usize::MAX) || predrop_env == 2; let gsz = if notile { 1 } else { tg };
    let (mut sti, mut stjhi, mut stjlo, mut stjmid) = (vec![0usize; gsz], vec![0usize; gsz], vec![0usize; gsz], vec![0usize; gsz]);
    eprintln!("TILE group {} block {}", gsz, tblk);
    let pvb = pvec.to_le_bytes();
    let (vp80, vc21, vr1f, vsgf, vone, vc6, vdl) = unsafe { (vdupq_n_f64(p80), vdupq_n_f64(c21), vdupq_n_f64(r1f), vdupq_n_f64(sgf), vdupq_n_f64(1.0), vdupq_n_f64(1.01e-6), vdupq_n_f64(dl)) };
    let (vlo, vhi, ve11, vz, v999) = unsafe { (vdupq_n_u64(1u64 << 50), vdupq_n_u64(1u64 << 62), vdupq_n_f64(1e-11), vdupq_n_f64(0.0), vdupq_n_f64(0.999e9)) };
    let (vrng, vc21p, vp80q, vb_lo, vb_hi, vbigm, one, vpv) = unsafe { (vdupq_n_u64((1u64 << 62) - dhe0), vdupq_n_f64(c21 * p80), vdupq_n_f64(p80 * p80), vdupq_n_f64(1.001e9), vdupq_n_f64(1e11), vdupq_n_u64(if pbig { !0u64 } else { 0 }), vdupq_n_u8(1), vld1q_u8(pvb.as_ptr())) };
    let mut fbuf3: Vec<u32> = vec![0u32; n2l + 72];
    // S2 key from the packed record (s2.k is freed after setup)
    macro_rules! k2at { ($j:expr) => { { let r = unsafe { kl2.get_unchecked($j) }; ((r.w0 as u128) | (((r.w1 & 0xfffffffff) as u128) << 64)) as i128 } } }
    // bandscan20 walk (env NOBS=1 turns it off): up to 4 of the steps "kp2[j - 1] > t => j -= 1" are taken without a branch.  kp2 is
    // nondecreasing, so the entries of kp2[..j] that exceed t are the last ones: the count below is the number of steps the loop would take,
    // capped at 4, and the exact loops that follow continue from there to the same end.
    let bsl: usize = if std::env::var("NOBS").is_ok() { usize::MAX } else { 4 };
    macro_rules! bstep { ($j:ident, $t:ident) => { if $j >= bsl { unsafe { let p = kp2.as_ptr().add($j); $j -= (*p.sub(1) > $t) as usize + (*p.sub(2) > $t) as usize + (*p.sub(3) > $t) as usize + (*p.sub(4) > $t) as usize; } } } }
    // ---- bandscan21 empty-run skip (env NOSKIP=1 turns it off; SKIPCHK=1 audits every skipped pair exactly).  State before the pair (i, V):
    // jhi is the exact window top of an earlier pair i' <= i of the same V (or n2l), so every S2 entry at index >= jhi has key > thi(i') >= thi(i).
    // Let kpj = kp2[jhi - 1], so k2[jhi - 1] < (kpj + 1) 2^KS, and lbq = floor(lo_b / 2^KS) (lo_b > 0).  If kp1[i] < aq = lbq - kpj - 1 then
    // k1[i] < (kp1[i] + 1) 2^KS <= aq 2^KS <= lo_b - (kpj + 1) 2^KS, hence tlo = lo_b - k1[i] > (kpj + 1) 2^KS > k2[jhi - 1] >= k2[j] for all
    // j < jhi (S2 keys are nondecreasing): no entry below jhi reaches tlo and no entry at or above jhi is <= thi.  The window of the pair is
    // empty, and since tlo <= thi the exact walk would end at jhi(i) = jlo(i) = jhi (also thi >= tlo > 0, so the pair is a visited one).
    // The reference does nothing for such a pair except jlo = jhi (hits += 0, no blocked exit because jhi >= bfloor is required here).
    // kp1 is nondecreasing, so the pairs skipped are a run i..i'; kp1[n1l] = u64::MAX stops the run (aq < 2^64 - 1), keys >= 2^100 saturate.
    let fsk = std::env::var("NOSKIP").is_err() && n2l > 0; let skchk = fsk && std::env::var("SKIPCHK").is_ok(); let (mut skc, mut skv) = (0u64, 0u64);
    assert!(lo <= hi && hi < (1i128 << 100));
    let kp1: Vec<u64> = s1.k.iter().map(|&k| { let t = k >> KS; if t >= u64::MAX as u128 { u64::MAX } else { t as u64 } }).chain(std::iter::once(u64::MAX)).collect();
    assert!(kp1.windows(2).all(|x| x[0] <= x[1]) && kp2.windows(2).all(|x| x[0] <= x[1]));
    // bandscan21 batch walk (env NOWALKB=1 turns it off; needs the walk table): see the note at walkb
    let usewb = wtab && std::env::var("NOWALKB").is_err(); assert!(KS == KSW && std::mem::size_of::<P3>() == 32 && s1.k.len() < (1usize << 32));
    let mut wbuf = vec![WR { i: 0, jlo: 0, jhi: 0 }; NB]; let mut skst = [0u64; 4];
    // bandscan22 flat batch (env NOFLAT=1 turns it off): only in the production configuration (batch walk, float-first, direct pre-test, no
    // stage B, no PREDROP audit); every other configuration, the pairs with walk status 3 and a batch with more than n2l hits use the per-pair code.
    let flat = usewb && pv && pff && pdir && ppre && !bfast && !baud && n2l <= (1usize << TSH) && NB <= (1usize << (32 - TSH)) && cfg!(not(g2sq)) && cfg!(not(walk)) && std::env::var("NOFLAT").is_err();
    let mut ovb = vec![[0u64; 2]; n2l / 64 + 2 * NB + 2]; let ovp = ovb.as_mut_ptr(); let mut o2b = vec![[0u64; 2]; n2l / 64 + 2 * NB + 2]; let o2p = o2b.as_mut_ptr();
    let mut pwv = vec![PW { pb: std::ptr::null(), of: [0; 16], hz: 0, mfirst: 0, mlast: 0, nw: 0, base: 0 }; NB]; let mut kf = vec![0u64; 2 * NB]; let mut vfqs = vec![0u8; 16 * NB]; let mut vhzs = vec![0u8; 16 * NB]; let mut ridxs = vec![0usize; NB]; let mut ihis = vec![0u64; NB];
    eprintln!("FLAT {}", flat);
    let xon = pv && std::env::var("NOX").is_err(); let xchk = xon && std::env::var("XCHK").is_ok(); let mut xau = AU { q2p: q2.as_ptr() as *const u8, vfqp: std::ptr::null(), n: 0, v: 0 }; let xmk: usize = if xon { 255 } else { 0 };
    let xbs: [usize; 3] = if xon { [XOFF[0], XOFF[1], XOFF[2]] } else { [ZROW; 3] };
    // bandscan27 row offsets of a pair as bytes (PW.of): of[t] = CW + POFF[t] + (byte t of vfq), t < 5; of[5 + k] = xbs[k] + (byte 5 + k of vfq & xmk)
    let (cofv, xmv) = { let (mut a, mut m) = ([0u8; 16], [0u8; 16]); assert!(WS <= 256 && NXP <= 3 && POFF == [0, 3, 8, 15, 26]);
        for t in 0..5 { a[t] = (CW + POFF[t]) as u8; m[t] = 255; } for k in 0..NXP { a[5 + k] = xbs[k] as u8; m[5 + k] = xmk as u8; } unsafe { (vld1q_u8(a.as_ptr()), vld1q_u8(m.as_ptr())) } };
    eprintln!("XBITMAP primes {} on {} WS {} XCHK {}", NXP, xon, WS, xchk);
    eprintln!("WALKB {} SKIP {} SKIPCHK {}", usewb, fsk, skchk);
    let mut bi = off;
    if sampmod == 0 { assert!(stride > 0); let n1l = s1.k.len(); let bis: Vec<usize> = (off..v.k.len()).step_by(stride).collect(); bi = v.k.len();
      for grp in bis.chunks(gsz) {
        for (s, &bi) in grp.iter().enumerate() {
            bcount += 1; let lo_b = lo - v.k[bi] as i128; let cvb = cv[bi];
            sti[s] = if n2l > 0 { let cut = lo_b - kmax2; s1.k.partition_point(|&k| (k as i128) < cut) } else { 0 }; stjhi[s] = n2l; stjlo[s] = n2l; stjmid[s] = n2l;
        }
        let mut bfloor: usize = if grp.len() == 1 || n2l == 0 { 0 } else { (n2l - 1) / tblk * tblk };
        loop { let mut alive = false;
          for (s, &bi) in grp.iter().enumerate() {
            if sti[s] >= n1l { continue; }
            let b = v.k[bi] as i128; let (lo_b, hi_b) = (lo - b, hi - b); let xc_b = xcut_i - b; let uvb = uv[bi] as usize; let cvb = cv[bi];
            let (mut jhi, mut jlo, mut jmid, mut i) = (stjhi[s], stjlo[s], stjmid[s], sti[s]);
            // bandscan21: lbq = floor(lo_b / 2^KS) (0 if lo_b <= 0: no skip); bf1: the skip needs jhi >= 1 and jhi >= bfloor (usize::MAX: off)
            let lbq: u64 = if lo_b > 0 { ((lo_b as u128) >> KS) as u64 } else { 0 }; let bf1: usize = if fsk && !usewb { bfloor.max(1) } else { usize::MAX };
            let hbq: u64 = if hi_b > 0 { ((hi_b as u128) >> KS) as u64 } else { 0 };
            let wc = WC { kp1: kp1.as_ptr(), kp2: kp2.as_ptr(), wt: wt.as_ptr(), s1k: s1.k.as_ptr(), kl2: kl2.as_ptr() as *const u64, hbq, lbq, wsh, ncell: ncell as u64, bfloor, n1l, n2l, fsk, skchk, lo_b, hi_b };
            let (mut wpos, mut wn, mut wst, mut wi) = (0usize, 0usize, 0u32, i);
            let (vqvb, vhvb) = unsafe { if pv { (vld1q_u8((qv.as_ptr() as *const u8).add(16 * bi)), vld1q_u8((hv.as_ptr() as *const u8).add(16 * bi))) } else { (vdupq_n_u8(0), vdupq_n_u8(0)) } };
            loop {
                let mut cnt = 0usize; let mut blocked = false;
                while i < n1l {
                    // (the records of a batch have increasing i < n1l, so after "i += 1" below, i <= the next record or i <= wi: the loop test stays valid)
                    // bandscan21 batch walk: take the next pair with a nonempty window from the buffer; when it is drained, i = wi and the
                    // status of the last batch decides (1: pair i is blocked; 2: no pair left; 3: pair i gets the exact walk below; 0: next batch)
                    let mut have = false;
                    if usewb {
                        if wpos == wn { i = wi;
                            if wst == 1 { blocked = true; break; } if wst == 2 { i = n1l; break; }
                            // bandscan22 flat batch (see the note at wflat and at `flat`): all records of this batch are processed here, in three flat loops
                            if wst == 0 { let r = unsafe { walkb(&wc, i, wbuf.as_mut_ptr(), &mut hits, &mut skst) }; wi = r.0; wn = r.1; wst = r.2; wpos = 0;
                                if flat && wn > 0 { unsafe {
                                    let wb = wbuf.as_ptr(); let mut th = 0usize; for r in 0..wn { let rec = *wb.add(r); th += (rec.jhi - rec.jlo) as usize; }
                                    if th <= n2l {
                                        let (pp1, pp2) = (p1.as_ptr() as *const u64, p2.as_ptr() as *const u64); let svp = sv.as_mut_ptr();
                                        let fb = fbuf.as_mut_ptr(); let flp = flb.as_mut_ptr(); let fa = fbuf2.as_mut_ptr(); let f2 = fbuf3.as_mut_ptr(); let q2p = q2.as_ptr() as *const u8; let c2p = c2.as_ptr(); let tblp = tbl.as_ptr(); let outp = outt.as_ptr();
                                        let kfp = kf.as_mut_ptr(); let vfqp = vfqs.as_mut_ptr(); let vhzp = vhzs.as_mut_ptr(); let rxp = ridxs.as_mut_ptr(); let ihp = ihis.as_mut_ptr(); let accp = acc.as_ptr();
                                        let pc = PC { wb, c1p: c1.as_ptr(), q1p: q1.as_ptr() as *const u8, h1p: h1.as_ptr() as *const u8, pp1, rowpat: rowpat.as_ptr(), bm: bm.as_ptr(), pwp: pwv.as_mut_ptr(), kfp, vfqp, vhzp, rxp, ihp, vqvb, vhvb, vpv, cvb, dbv: r1q.wrapping_sub(*kqv.get_unchecked(bi)), cofv, xmv };
                                        pflat(&pc, wn); // bandscan28: wflat takes the number of pairs wn (the word count returned by pflat is not used)
                                        let mut dg = [0u64; 3];
                                        xau.vfqp = vfqp as *const u8; let (natot, n2tot) = if xchk { wflat::<true>(pwv.as_ptr(), wn, fa, f2, &mut dg, &mut xau, ovp, o2p) } else { wflat::<false>(pwv.as_ptr(), wn, fa, f2, &mut dg, &mut xau, ovp, o2p) };
                                        dg[2] += (natot + n2tot) as u64;
                                        // lists f2 and fb (sa | sb candidates of all pairs): sflat
                                        let sf = SF { q2p, vfqp: vfqp as *const u8, vhzp: vhzp as *const u8, rxp: rxp as *const usize, c2p, accp, tblp, outp, kfp: kfp as *const u64, pp2, ihp: ihp as *const u64, g: *gv.get_unchecked(bi) * sqid, p80, c21, r1f, sgf, dl };
                                        let c0 = cnt; let (nf, mut cout, mut kc) = sflat(&sf, f2, n2tot, fb, flp, svp, cnt);
                                        // list fa: bandscan16 pre-test (ftest, same operations per lane), float-first: kept / big lanes are 16-prime tested
                                        *fa.add(natot) = *fa.add(natot.max(1) - 1); let mut c = 0usize; let mut nbig = 0u64;
                                        #[allow(unused_mut)] let mut nfail = 0usize;
                                        #[cfg(diag)] { for cc in 0..natot { let e = *fa.add(cc); nfail += (vmaxvq_u8(vceqq_u8(vld1q_u8(q2p.add(16 * (e & JM) as usize)), vld1q_u8(vfqp.add(16 * (e >> TSH) as usize)))) != 0) as usize; } }
                                        let fc = FC { kfp: kfp as *const u64, pp2, q2p, vfqp: vfqp as *const u8, ihp: ihp as *const u64, g: *gv.get_unchecked(bi) * sqid, dhe0, c21p: c21 * p80, p80q: p80 * p80, r1f, p80, sgf, dl, rng: (1u64 << 62) - dhe0, bigm: if pbig { !0u64 } else { 0 }, bigchk };
                                        let rf = fflat(&fc, fa, natot, svp, kc); kc = rf.0; nbig += rf.1; let _ = c;
                                        big += nbig; if cfg!(diag) { cout += (natot - nfail) as u64; }
                                        // counters: the per-pair sums of the reference loop (drp = entries dropped by the two pre-tests; diag: without the nfail entries)
                                        let drp = nf + natot - nfail - (kc - c0); opp_ok_n += drp as u64; cnt = kc;
                                        skipped += (th - (kc - c0) - drp) as u64;
                                        pf_in += dg[0]; sm_in += dg[1]; flagged += dg[2]; pf_out += cout & 0xffffffff; sm_out += cout >> 32;
                                        let rec = *wb.add(wn - 1); jlo = rec.jlo as usize; jhi = rec.jhi as usize; wpos = wn;
                                        if cnt >= CAP { break; }
                                    } } }
                                continue; }
                            wst = 0; wi = i + 1;
                        } else { let r = unsafe { *wbuf.get_unchecked(wpos) }; wpos += 1; i = r.i as usize; jlo = r.jlo as usize; jhi = r.jhi as usize; have = true; }
                    }
                    let a1: i128; let nwin: usize;
                    if have { a1 = if bfast { s1.k[i] as i128 } else { 0 }; nwin = jhi - jlo; } else {
                    if jhi >= bf1 { unsafe {
                        // bandscan21 empty-run skip (see the note at fsk)
                        let aq = lbq.saturating_sub(*kp2.get_unchecked(jhi - 1)).saturating_sub(1); let kq = kp1.as_ptr();
                        if *kq.add(i) < aq { #[allow(unused_variables)] let i0 = i; i += 1; while *kq.add(i) < aq { i += 1; }
                            #[cfg(stat)] { st_pr += 1; st_pru += (i - i0) as u64; }
                            if skchk { for ii in i0..i { let a1 = s1.k[ii] as i128; let (thi, tlo) = (hi_b - a1, lo_b - a1); skc += 1;
                                if !(tlo > 0 && tlo <= thi && k2at!(jhi - 1) < tlo && (jhi == n2l || k2at!(jhi) > thi)) { skv += 1; } } }
                            jlo = jhi; if i >= n1l { break; } } } }
                    let a1x = s1.k[i] as i128; let thi = hi_b - a1x; if thi < 0 { i = n1l; break; } let tlo = lo_b - a1x; a1 = a1x;
                    let tp = ((thi as u128) >> KS) as u64;
                    if wtab { jhi = unsafe { *wt.get_unchecked(((tp >> wsh) + 1).min(ncell as u64) as usize) } as usize; }
                    bstep!(jhi, tp); unsafe { while jhi > 0 && *kp2.get_unchecked(jhi - 1) > tp { jhi -= 1; } }
                    while jhi > 0 && kp2[jhi - 1] >= tp && k2at!(jhi - 1) > thi { jhi -= 1; }
                    if jhi < bfloor { blocked = true; break; } // this pair belongs to a lower block (jhi is final here; the walk resumes from it)
                    if tlo <= 0 { jlo = 0; } else { let tq = ((tlo as u128) >> KS) as u64;
                        if wtab { jlo = unsafe { *wt.get_unchecked(((tq >> wsh) + 1).min(ncell as u64) as usize) } as usize; }
                        bstep!(jlo, tq); unsafe { while jlo > 0 && *kp2.get_unchecked(jlo - 1) > tq { jlo -= 1; } }
                        while jlo > 0 && kp2[jlo - 1] >= tq && k2at!(jlo - 1) >= tlo { jlo -= 1; } }
                    nwin = jhi - jlo; hits += nwin as u64; }
                    #[cfg(walk)] { i += 1; continue; }
                    if nwin != 0 {
                        let ridx = (((c1[i] ^ cvb) & 0x18) | ((c1[i].wrapping_add(cvb)) & 7)) as usize * 16;
                        let row = &acc[ridx..][..16];
                        let c0 = cnt; let ihi = (i as u64) << 32; let mut drp = 0usize;
                        if pv {
                            unsafe {
                                // bandscan20: forbidden residues f = (p - (r'(S1) + r'(V)) mod p) mod p for the 16 primes, bytewise in NEON (same bytes as forb2; checked at startup)
                                let vfq = { let s = vaddq_u8(vld1q_u8((q1.as_ptr() as *const u8).add(16 * i)), vqvb); let m = vminq_u8(s, vsubq_u8(s, vpv)); vandq_u8(vsubq_u8(vpv, m), vtstq_u8(m, m)) };
                                let vhz = vorrq_u8(vld1q_u8((h1.as_ptr() as *const u8).add(16 * i)), vhvb);
                                let fql = vgetq_lane_u64::<0>(vreinterpretq_u64_u8(vfq)) as usize; let hzl = vgetq_lane_u64::<0>(vreinterpretq_u64_u8(vhz));
                                let row8 = acc.as_ptr().add(ridx);
                                let mut midj = 0usize; let mut tabp = ctab_b.as_ptr(); if bfast { let tmv = xc_b - a1; let tmq = if tmv <= 0 { 0 } else { ((tmv as u128) >> KS) as u64 }; while jmid > 0 && *kp2.get_unchecked(jmid - 1) >= tmq { jmid -= 1; } midj = jmid; tabp = ctab_b.as_ptr().add(64 * (*u1.get_unchecked(i) as usize + uvb)); }
                                // bandscan15 bitmaps, 64 S2 entries per word.  Class patterns (the set of S2 classes allowed for opposite / same A / same B
                                // on this row) and "residue = v" at 3, 5, 7, 11, 13.  o / sa / sb are supersets of the entries with pb bit 0 / 1 / 2;
                                // bandscan20: wstage (own function) lists the set bits of u = o & !(sa | sb) in fa and of u2 = sa | sb in f2; then plain loops over the lists.
                                let rpp = rowpat.as_ptr().add((ridx / 16) * 3);
                                let mut of = [0usize; NPK]; of[..8].copy_from_slice(&[*rpp as usize, *rpp.add(1) as usize, *rpp.add(2) as usize, CW + (fql & 255), CW + 3 + ((fql >> 8) & 255), CW + 8 + ((fql >> 16) & 255), CW + 15 + ((fql >> 24) & 255), CW + 26 + ((fql >> 32) & 255)]); for k in 0..NXP { of[8 + k] = xbs[k] + ((fql >> (40 + 8 * k)) & xmk); } let mut vfb = [0u8; 16]; vst1q_u8(vfb.as_mut_ptr(), vfq); xau.vfqp = vfb.as_ptr();
                                let za: [u64; 5] = [((hzl >> 7) & 1).wrapping_sub(1), ((hzl >> 15) & 1).wrapping_sub(1), ((hzl >> 23) & 1).wrapping_sub(1), ((hzl >> 31) & 1).wrapping_sub(1), ((hzl >> 39) & 1).wrapping_sub(1)];
                                let (w0, w1) = (jlo >> 6, (jhi - 1) >> 6); let mut dg = [0u64; 3];
                                let fb = fbuf.as_mut_ptr(); let flp = flb.as_mut_ptr(); let fa = fbuf2.as_mut_ptr(); let f2 = fbuf3.as_mut_ptr(); let q2p = q2.as_ptr() as *const u8; let c2p = c2.as_ptr(); let tblp = tbl.as_ptr(); let outp = outt.as_ptr(); let cl2p = cl2.as_ptr();
                                let (nraw, n2raw) = if xchk { wstage::<true>(bm.as_ptr().add(w0 * WS), &of, &za, w1 - w0 + 1, !0u64 << (jlo & 63), !0u64 >> (63 - ((jhi - 1) & 63)), w0 << 6, fa, f2, &mut dg, &mut xau) } else { wstage::<false>(bm.as_ptr().add(w0 * WS), &of, &za, w1 - w0 + 1, !0u64 << (jlo & 63), !0u64 >> (63 - ((jhi - 1) & 63)), w0 << 6, fa, f2, &mut dg, &mut xau) };
                                dg[2] += (nraw + n2raw) as u64; // FLAGGED = number of set bits of u | u2 (u and u2 are disjoint)
                                let (mut na, mut nf, mut cout) = (0usize, 0usize, 0u64);
                                // opposite-only candidates (list fa): exact 16-prime test, pb = 1 iff no residue matches (bits 1, 2 of pb need a bit of
                                // sa | sb); the list is compacted in place (na <= c), survivors keep their order.
                                // float-first (pff): the list goes to the pre-test untested; the 16-prime test is applied to what the pre-test does not drop.
                                if pff { na = nraw; }
                                else if !bfast { for c in 0..nraw { let j = *fa.add(c) as usize;
                                        let any = vmaxvq_u8(vceqq_u8(vld1q_u8(q2p.add(16 * j)), vfq));
                                        *fa.add(na) = j as u32; na += (any == 0) as usize; } cout += na as u64; }
                                else { for c in 0..nraw { let j = *fa.add(c) as usize;
                                        let any = vmaxvq_u8(vceqq_u8(vld1q_u8(q2p.add(16 * j)), vfq));
                                        let pb = ((any == 0) as u64) & (((j >= midj) as u64) | (*tabp.add(*cl2p.add(j) as usize) as u64 & 1));
                                        *fa.add(na) = j as u32; na += pb as usize; } cout += na as u64; }
                                // sa | sb candidates (list f2): exact 16-prime test with flags (bandscan8), survivors to the list fb
                                for c in 0..n2raw { let j = *f2.add(c) as usize;
                                        let mq = vceqq_u8(vld1q_u8(q2p.add(16 * j)), vfq);
                                        let val = vsraq_n_u8(vandq_u8(mq, one), vbicq_u8(vhz, mq), 2);
                                        let s = vaddlvq_u8(val) as usize;
                                        let e = *row8.add(*c2p.add(j) as usize) as u64;
                                        let mut pb = (e & 7) & (*tblp.add(s) as u64);
                                        if bfast { pb &= (((j >= midj) as u64) | (*tabp.add(*cl2p.add(j) as usize) as u64 & 1)).wrapping_neg(); }
                                        cout += *outp.add(pb as usize);
                                        *fb.add(nf) = j as u32; *flp.add(nf) = pb as u8; nf += (pb != 0) as usize; }
                                let mut kc = cnt;
                                if (na | nf) != 0 {
                                let (pp1, pp2) = (p1.as_ptr() as *const u64, p2.as_ptr() as *const u64); let svp = sv.as_mut_ptr();
                                let db = r1q.wrapping_sub(*kqv.get_unchecked(bi)).wrapping_sub(*pp1.add(2 * i));
                                let vb1 = vdupq_n_u64(db); let vb1e = vdupq_n_u64(db.wrapping_sub(dhe0));
                                let vg1 = vdupq_n_f64(f64::from_bits(*pp1.add(2 * i + 1))); let vg = vdupq_n_f64(*gv.get_unchecked(bi) * sqid);
                                #[cfg(g2sq)] let vgg = { let t = vmulq_f64(vg1, vg); vmulq_f64(t, t) };
                                // bandscan16 pre-test of two opposite-only candidates: the bandscan10/15 operations, bit for bit, in fewer instructions.
                                // dhf = fl(dh) and d1 = dhf p80 exactly (p80 is a power of two), so fl(c21 p80 + p80^2 dhf) = p80 fl(c21 + d1),
                                // eps = fl(dhf p80 fl(c21 + d1)) = fl(d1 fl(c21 + d1)) and xf = fl(r1f - dhf p80) = fl(r1f - d1): same doubles as before.
                                // Range and eps tests merged, xp test dropped: see the note at pdir.  Returns all ones in the lanes that are dropped.
                                macro_rules! ftest { ($ja:expr, $jb:expr) => { {
                                    let b0 = vld1q_u64(pp2.add(2 * $ja)); let b1 = vld1q_u64(pp2.add(2 * $jb)); let kq = vtrn1q_u64(b0, b1);
                                    let dhf = vcvtq_f64_u64(vsubq_u64(vb1, kq)); let dhe = vsubq_u64(vb1e, kq);
                                    let eps = vmulq_f64(dhf, vfmaq_f64(vc21p, dhf, vp80q));
                                    let xf = vfmsq_f64(vr1f, dhf, vp80); let xp = vsubq_f64(vsgf, xf);
                                    #[cfg(not(g2sq))] let r = { let gs = vmulq_f64(vg1, vreinterpretq_f64_u64(vtrn2q_u64(b0, b1))); let dz = vmulq_f64(gs, vg); vmulq_f64(dz, dz) };
                                    #[cfg(g2sq)] let r = { let g = vreinterpretq_f64_u64(vtrn2q_u64(b0, b1)); vmulq_f64(vmulq_f64(g, g), vgg) };
                                    let nu = vfmaq_f64(vone, xp, r); let ny = vmulq_f64(vaddq_f64(xf, r), r);
                                    let sm = vdivq_f64(vminq_f64(nu, ny), vmulq_f64(r, eps));
                                    let fr = vabsq_f64(vsubq_f64(sm, vrndnq_f64(sm))); let thr = vfmaq_f64(vc6, sm, vdl);
                                    let far = vandq_u64(vcgtq_u64(vrng, dhe), vcgtq_f64(fr, thr)); (vandq_u64(far, vcltq_f64(sm, v999)), sm, far) } } }
                                // list fa: opposite-only candidates (all with flag 1; float-first: not yet 16-prime tested); list fb: the sa | sb survivors with flags
                                let mut dra = 0usize; let mut nbig = 0u64;
                                if pdir { *fa.add(na) = *fa.add(na.max(1) - 1); let kcs = kc; let mut c = 0usize;
                                    #[cfg(diag)] let mut nfail = 0usize;
                                    #[cfg(diag)] { if pff { for cc in 0..na { nfail += (vmaxvq_u8(vceqq_u8(vld1q_u8(q2p.add(16 * (*fa.add(cc) as usize))), vfq)) != 0) as usize; } } }
                                    while c < na { let (ja, jb) = (*fa.add(c) as usize, *fa.add(c + 1) as usize); c += 2;
                                        let (ok, sm, far) = ftest!(ja, jb);
                                        if vminvq_u32(vreinterpretq_u32_u64(ok)) != 0 { continue; }
                                        // certain-big lanes (see the note at pbig): counted in big here, not kept
                                        let bg = vandq_u64(vandq_u64(far, vbigm), vandq_u64(vcgtq_f64(sm, vb_lo), vcltq_f64(sm, vb_hi)));
                                        let okb = if bigchk { ok } else { vorrq_u64(ok, bg) }; let (mut k0, mut k1) = (vgetq_lane_u64::<0>(okb) == 0, (vgetq_lane_u64::<1>(okb) == 0) & (c <= na)); let (mut g0, mut g1) = (vgetq_lane_u64::<0>(bg) & 1, vgetq_lane_u64::<1>(bg) & (c <= na) as u64); let bm_ = (bigchk as u64) << 31;
                                        // float-first: a lane that the pre-test does not drop is kept, or counted in big, only if it passes the exact 16-prime test
                                        if pff { let t0 = vmaxvq_u8(vceqq_u8(vld1q_u8(q2p.add(16 * ja)), vfq)) == 0; let t1 = vmaxvq_u8(vceqq_u8(vld1q_u8(q2p.add(16 * jb)), vfq)) == 0;
                                            k0 &= t0; k1 &= t1; g0 &= t0 as u64; g1 &= t1 as u64; }
                                        nbig += (g0 + g1) * (1 - bigchk as u64); // BIGCHK=1: nothing is dropped by this rule, the lanes are kept with bit 31 set and audited in the final loop
                                        *svp.add(kc) = ihi | (1u64 << 28) | (g0 * bm_) | ja as u64; kc += k0 as usize;
                                        *svp.add(kc) = ihi | (1u64 << 28) | (g1 * bm_) | jb as u64; kc += k1 as usize; }
                                    dra = na - (kc - kcs); big += nbig;
                                    // diag build: the entries of fa that fail the 16-prime test are "skipped", not "opp_ok", and do not count in PF out (as in bandscan19)
                                    #[cfg(diag)] { if pff { dra -= nfail; cout += (na - nfail) as u64; } }
                                } else { for c in 0..na { *fb.add(nf) = *fa.add(c); *flp.add(nf) = 1; nf += 1; } }
                                if ppre {
                                    // the list fb holds the sa | sb survivors (and, with pdir off, the opposite-only ones): bandscan15 pre-test, unchanged
                                    *fb.add(nf) = *fb.add(nf.max(1) - 1); *flp.add(nf) = 0;
                                    let kc0 = kc; let mut c = 0usize;
                                    while c < nf {
                                        let (ja, jb) = (*fb.add(c) as usize, *fb.add(c + 1) as usize);
                                        let b0 = vld1q_u64(pp2.add(2 * ja)); let b1 = vld1q_u64(pp2.add(2 * jb));
                                        let dh = vsubq_u64(vb1, vtrn1q_u64(b0, b1));
                                        let gs = vmulq_f64(vg1, vreinterpretq_f64_u64(vtrn2q_u64(b0, b1)));
                                        let d1 = vmulq_f64(vcvtq_f64_u64(dh), vp80);
                                        let eps = vmulq_f64(d1, vaddq_f64(vc21, d1));
                                        let xf = vsubq_f64(vr1f, d1); let xp = vsubq_f64(vsgf, xf);
                                        let dz = vmulq_f64(gs, vg); let r = vmulq_f64(dz, dz);
                                        let nu = vfmaq_f64(vone, xp, r); let ny = vmulq_f64(vaddq_f64(xf, r), r);
                                        let sm = vdivq_f64(vminq_f64(nu, ny), vmulq_f64(r, eps));
                                        let fr = vabsq_f64(vsubq_f64(sm, vrndnq_f64(sm))); let thr = vfmaq_f64(vc6, sm, vdl);
                                        let ok = vandq_u64(vandq_u64(vandq_u64(vcgeq_u64(dh, vlo), vcltq_u64(dh, vhi)), vandq_u64(vcgtq_f64(eps, ve11), vcgtq_f64(xp, vz))), vandq_u64(vcltq_f64(sm, v999), vcgtq_f64(fr, thr)));
                                        let (m0, m1) = (vgetq_lane_u64::<0>(ok) & 1, vgetq_lane_u64::<1>(ok) & 1);
                                        if (m0 & m1) == 1 && (flp.add(c) as *const u16).read_unaligned() == 0x0101 { c += 2; continue; }
                                        let (fa, fc) = (*flp.add(c) as u64, *flp.add(c + 1) as u64);
                                        *sv.get_unchecked_mut(kc) = ihi | (fa << 28) | ja as u64; kc += (1 - (((fa == 1) as u64) & m0)) as usize;
                                        *sv.get_unchecked_mut(kc) = ihi | (fc << 28) | jb as u64; kc += (((c + 1 < nf) as u64) & (1 - (((fc == 1) as u64) & m1))) as usize;
                                        c += 2;
                                    }
                                    // drp: entries dropped by the pre-test = opposite-only candidates proved inert + list drops (float-first, non-diag
                                    // build: also the fa entries that fail the 16-prime test, so opp_ok is larger and skipped smaller by the same number)
                                    drp = nf - (kc - kc0) + dra; opp_ok_n += drp as u64; cnt = kc;
                                } else { for c in 0..nf { *sv.get_unchecked_mut(cnt + c) = ihi | ((*flp.add(c) as u64) << 28) | *fb.add(c) as u64; } cnt += nf; }
                                }
                                pf_in += dg[0]; sm_in += dg[1]; flagged += dg[2]; pf_out += cout & 0xffffffff; sm_out += cout >> 32;
                            }
                        } else {
                            for j in jlo..jhi { let fl = row[c2[j] as usize]; sv[cnt] = ihi | ((fl as u64) << 28) | j as u64; cnt += (fl != 0) as usize; }
                        }
                        skipped += (nwin - (cnt - c0) - drp) as u64;
                    }
                    i += 1; if cnt >= CAP { break; }
                }
                #[cfg(prof1)] { opp_ok_n += cnt as u64; cnt = 0; }
                if (fast && !ppre) || (prechk && fast0) { unsafe {
                    // bandscan10 vector pre-test (2 survivors per step); drops opp-only survivors proved inert, keeps the rest in order
                    let vbase = vdupq_n_u64(r1q.wrapping_sub(kqv[bi])); let vg = vdupq_n_f64(gv[bi] * sqid);
                    let (vp80, vc21, vr1f, vsgf, vone, vc6, vdl) = (vdupq_n_f64(p80), vdupq_n_f64(c21), vdupq_n_f64(r1f), vdupq_n_f64(sgf), vdupq_n_f64(1.0), vdupq_n_f64(1.01e-6), vdupq_n_f64(dl));
                    let (vlo, vhi, ve11, vz, v999) = (vdupq_n_u64(1u64 << 50), vdupq_n_u64(1u64 << 62), vdupq_n_f64(1e-11), vdupq_n_f64(0.0), vdupq_n_f64(0.999e9));
                    let (pp1, pp2) = (p1.as_ptr() as *const u64, p2.as_ptr() as *const u64);
                    let (mut kc, mut idx) = (0usize, 0usize);
                    while idx < cnt {
                        let two = idx + 1 < cnt;
                        let e0 = *sv.get_unchecked(idx); let e1 = if two { *sv.get_unchecked(idx + 1) } else { e0 };
                        let a0 = vld1q_u64(pp1.add(2 * (e0 >> 32) as usize)); let a1 = vld1q_u64(pp1.add(2 * (e1 >> 32) as usize));
                        let b0 = vld1q_u64(pp2.add(2 * (e0 & 0xfffffff) as usize)); let b1 = vld1q_u64(pp2.add(2 * (e1 & 0xfffffff) as usize));
                        let dh = vsubq_u64(vsubq_u64(vbase, vtrn1q_u64(a0, a1)), vtrn1q_u64(b0, b1));
                        let gs = vmulq_f64(vreinterpretq_f64_u64(vtrn2q_u64(a0, a1)), vreinterpretq_f64_u64(vtrn2q_u64(b0, b1)));
                        let d1 = vmulq_f64(vcvtq_f64_u64(dh), vp80);
                        let eps = vmulq_f64(d1, vaddq_f64(vc21, d1));
                        let xf = vsubq_f64(vr1f, d1); let xp = vsubq_f64(vsgf, xf);
                        let dz = vmulq_f64(gs, vg); let r = vmulq_f64(dz, dz);
                        let nu = vfmaq_f64(vone, xp, r); let ny = vmulq_f64(vaddq_f64(xf, r), r);
                        let sm = vdivq_f64(vminq_f64(nu, ny), vmulq_f64(r, eps));
                        let fr = vabsq_f64(vsubq_f64(sm, vrndnq_f64(sm))); let thr = vfmaq_f64(vc6, sm, vdl);
                        let ok = vandq_u64(vandq_u64(vandq_u64(vcgeq_u64(dh, vlo), vcltq_u64(dh, vhi)), vandq_u64(vcgtq_f64(eps, ve11), vcgtq_f64(xp, vz))), vandq_u64(vcltq_f64(sm, v999), vcgtq_f64(fr, thr)));
                        let (m0, m1) = (vgetq_lane_u64::<0>(ok) & 1, vgetq_lane_u64::<1>(ok) & 1);
                        if prechk { *sv.get_unchecked_mut(idx) = e0 | (m0 << 31); if two { *sv.get_unchecked_mut(idx + 1) = e1 | (m1 << 31); } }
                        else {
                            let dr0 = ((((e0 >> 28) & 7) == 1) as u64) & m0; *sv.get_unchecked_mut(kc) = e0; kc += (1 - dr0) as usize;
                            if two { let dr1 = ((((e1 >> 28) & 7) == 1) as u64) & m1; *sv.get_unchecked_mut(kc) = e1; kc += (1 - dr1) as usize; }
                        }
                        idx += 2;
                    }
                    if !prechk { opp_ok_n += (cnt - kc) as u64; cnt = kc; }
                } }
                for idx in 0..cnt {
                    let e = sv[idx]; let j = (e & 0xfffffff) as usize; let i = (e >> 32) as usize; let fl = (e >> 28) & 7;
                    let r2e = unsafe { kl2.get_unchecked(j) }; let (k2j, l2j, m2j) = ((r2e.w0 as u128) | (((r2e.w1 & 0xfffffffff) as u128) << 64), ((r2e.w2 as u128) | ((r2e.w3 as u128) << 64)) as i128, (r2e.w1 >> 40) << n1);
                    if baud { let cur = [nonpos, big, nofloat, fpass, modq, sfa, sna, ssa, sfb, snb, ssb, opp_ok_n, sa_ok_n, sb_ok_n, pre_same, skipped];
                        if pmark { for q in 0..16 { dlt[q] += cur[q] - snap[q]; } if [2usize, 4, 6, 7, 9, 10].iter().any(|&q| cur[q] != snap[q]) { println!("PDLINE mask {}", pmask); } pmark = false; }
                        let tmv = xcut_i - v.k[bi] as i128 - s1.k[i] as i128; let tmq = if tmv <= 0 { 0 } else { ((tmv as u128) >> KS) as u64 };
                        if kp2[j] < tmq && ctab_b[64 * (u1[i] as usize + uv[bi] as usize) + cl2[j] as usize] == 0 {
                            let zm = s1.m[i] | m2j | v.m[bi]; predrop_n += 1; pmark = true; snap = cur; pmask = zm; dfl[fl as usize] += 1;
                            let x = s1.k[i] + k2j + v.k[bi]; let kr = unsafe { kl2.get_unchecked(j) }; let l2j = ((kr.w2 as u128) | ((kr.w3 as u128) << 64)) as i128;
                            let lr = fci(ltot - 2 * (s1.l[i] + l2j + v.l[bi])) * isc; let rho = lr.exp();
                            let eps = (fcv(r1 - x) * isc) * (fcv(r2 - x) * isc); let xf = fcv(x) * isc; let xp = sgf - xf; let t_ = tstar;
                            let (el_, eh_) = (eps - 1e-14, eps + 1e-14);
                            let od = el_ * t_ >= (1.0 + 1e-9) * (xp + rho).min(xf + 1.0 / rho);
                            let sd = |bb: f64, rr: f64| -> bool { el_ * t_ >= 2.0 * bb * (1.0 + 1e-9) || eh_ * rr * (1.0 + 1e-9) <= 2.0 * t_ || eh_ * eh_ * rr <= 4.0 * bb * (1.0 - 1e-9)
                                || { let m = (bb * rr).max(t_ * eps * rr).max(t_ * t_); bb * rr - t_ * eps * rr + t_ * t_ <= -(1e-9 * m + 1e-13 * t_ * rr) } };
                            let ad = lr < lna || sd(xp, rho); let bd = lr > lnb || sd(xf, 1.0 / rho);
                            if !((fl & 1 == 0 || od) && (fl & 2 == 0 || ad) && (fl & 4 == 0 || bd)) { clsviol += 1; println!("PDVIOL mask {} fl {}", zm, fl); }
                            prng ^= prng << 13; prng ^= prng >> 7; prng ^= prng << 17; if pdsmod > 0 && (prng % pdsmod == 0 || fl & 6 != 0) { println!("PDS mask {} fl {}", zm, fl); }
                        } }
                    if prechk { let chk = nonpos + big + nofloat + fpass; if prej && chk != pchk { viol += 1; } prej = false; pchk = chk; }
                    if prechk && fast0 && fl & 1 == 1 {
                        let x = s1.k[i] + k2j + v.k[bi];
                        let dh = r1q.wrapping_sub(p1[i][0]).wrapping_sub(p2[j][0]).wrapping_sub(kqv[bi]);
                        let d1 = dh as f64 * p80; let eps_s = d1 * (c21 + d1); let xf_s = r1f - d1; let xp_s = sgf - xf_s;
                        let dz = f64::from_bits(p1[i][1]) * f64::from_bits(p2[j][1]) * (gv[bi] * sqid); let r = dz * dz;
                        let nu = xp_s.mul_add(r, 1.0); let ny = (xf_s + r) * r; let sm = (if nu < ny { nu } else { ny }) / (r * eps_s);
                        let fr = (sm - sm.round()).abs(); let thr = sm.mul_add(dl, 1.01e-6);
                        let rej_s = dh >= (1u64 << 50) && dh < (1u64 << 62) && eps_s > 1e-11 && xp_s > 0.0 && sm < 0.999e9 && fr > thr;
                        let rej = (e >> 31) & 1 == 1; if rej != rej_s { vmis += 1; }
                        prej = rej; nrej += rej as u64; ntest += 1;
                        if rej && !(x < r1) { viol += 1; }
                        if rej && x < r1 { let eps = (fcv(r1 - x) * isc) * (fcv(r2 - x) * isc); let xf = fcv(x) * isc; let xp = sgf - xf;
                            let lr = fci(ltot - 2 * (s1.l[i] + l2j + v.l[bi])) * isc; let rr = lr.exp(); let u = (xp + rr) / eps; let y = (xf + 1.0 / rr) / eps; let smr = if u < y { u } else { y };
                            let rd = ((sm - smr) / smr).abs(); if rd > maxrd { maxrd = rd; } }
                    }
                    let (opp, sa_b, sb_b) = (fl & 1 != 0, fl & 2 != 0, fl & 4 != 0);
                    let (sa_b, sb_b) = if nss { (false, false) } else { (sa_b, sb_b) }; if sa_b || sb_b { pre_same += 1; }
                    if !(opp || sa_b || sb_b) { skipped += 1; continue; }
                    let x = s1.k[i] + k2j + v.k[bi];
                    let lr = fci(ltot - 2 * (s1.l[i] + l2j + v.l[bi])) * isc;
                    let sa = sa_b && (nofilter || lr >= lna); let sb_f = sb_b && (nofilter || lr <= lnb);
                    if opp { opp_ok_n += 1; } if sa { sa_ok_n += 1; } if sb_f { sb_ok_n += 1; }
                    if !(opp || sa || sb_f) { skipped += 1; continue; }
                    let zm = s1.m[i] | m2j | v.m[bi];
                    if maxp == usize::MAX { println!("ALL {}", zm); }
                    let eps = if r2 != 0 { (fcv(r1 - x) * isc) * (fcv(r2 - x) * isc) } else { let xf = fcv(x) * isc; 1.0 - xf * (sgf - xf) };
                    let xf = fcv(x) * isc; let xp = sgf - xf;
                    let rho = if cfg!(noexp) { 1.0 + lr } else { lr.exp() };
                    if !(eps > 0.0) { nonpos += 1; continue; }
                    let u = (xp + rho) / eps; let y = (xf + 1.0 / rho) / eps;
                    let (sm, is_u) = if u < y { (u, true) } else { (y, false) };
                    if printed < maxp && maxp != usize::MAX { printed += 1; println!("SAMP mask {} eps {:.17e} u {:.17e} y {:.17e}", zm, eps, u, y); }
                    if sm >= 1e9 { big += 1; }
                    let tol = 1e-14 * sm + 1e-28 / (eps * eps);
                    if bigchk && (e >> 31) & 1 == 1 { bchk += 1; if !(sm >= 1e9) || tol >= 0.25 || (sm - sm.round()).abs() < tol || fl != 1 { bviol += 1; } }
                    if !opp { } else if tol >= 0.25 { nofloat += 1; println!("NOFLOAT mask {} eps {:.17e}", zm, eps); }
                    else if sm >= 0.5 { let c = sm.round(); if (sm - c).abs() < tol { fpass += 1;
                        let cq = (c as u64) % Q; let (dd, nn, dcc, ncc) = getq2(&w, zm);
                        let delta = sb(mm(dd, dcc), mm(nn, ncc));
                        let lhs = mm(cq, delta);
                        let rhs = if is_u { ad(mm(ncc, dd), mm(dcc, dcc)) } else { ad(mm(nn, dcc), mm(dd, dd)) };
                        if lhs == rhs { modq += 1; println!("SURV mask {} cand {} {} eps {:.9e}", zm, c, if is_u { "u" } else { "y" }, eps); } } }
                    if sa && rho * eps * eps >= 4.0 * xp * (1.0 - 1e-6) { sfa += 1; let (ys, tl) = same_cand(eps, xp, rho);
                        if tl >= 0.25 { sna += 1; println!("SAMENOFLOAT A mask {} eps {:.9e}", zm, eps); }
                        else if ys >= 0.5 { let c = ys.round(); if (ys - c).abs() < tl { let cq = (c as u64) % Q; let (dd, nn, dcc, ncc) = getq2(&w, zm);
                            let delta = sb(mm(dd, dcc), mm(nn, ncc)); let t = ad(sb(mm(mm(dd, dd), mm(cq, cq)), mm(delta, cq)), mm(dd, ncc));
                            if t == 0 { ssa += 1; println!("SAMESURV A mask {} cand {} eps {:.9e}", zm, c, eps); } } } }
                    if sb_f && eps * eps >= 4.0 * xf * rho * (1.0 - 1e-6) { sfb += 1; let (ys, tl) = same_cand(eps, xf, 1.0 / rho);
                        if tl >= 0.25 { snb += 1; println!("SAMENOFLOAT B mask {} eps {:.9e}", zm, eps); }
                        else if ys >= 0.5 { let c = ys.round(); if (ys - c).abs() < tl { let cq = (c as u64) % Q; let (dd, nn, dcc, ncc) = getq2(&w, zm);
                            let delta = sb(mm(dd, dcc), mm(nn, ncc)); let t = ad(sb(mm(mm(dcc, dcc), mm(cq, cq)), mm(delta, cq)), mm(dcc, nn));
                            if t == 0 { ssb += 1; println!("SAMESURV B mask {} cand {} eps {:.9e}", zm, c, eps); } } } }
                }
                if prechk { let chk = nonpos + big + nofloat + fpass; if prej && chk != pchk { viol += 1; } prej = false; pchk = chk; }
                if baud && pmark { let cur = [nonpos, big, nofloat, fpass, modq, sfa, sna, ssa, sfb, snb, ssb, opp_ok_n, sa_ok_n, sb_ok_n, pre_same, skipped];
                    for q in 0..16 { dlt[q] += cur[q] - snap[q]; } if [2usize, 4, 6, 7, 9, 10].iter().any(|&q| cur[q] != snap[q]) { println!("PDLINE mask {}", pmask); } pmark = false; }
                if i >= n1l || blocked { break; }
            }
            sti[s] = i; stjhi[s] = jhi; stjlo[s] = jlo; stjmid[s] = jmid; if i < n1l { alive = true; }
          }
          if !alive || bfloor == 0 { break; } bfloor -= tblk;
        }
      }
    }
    while bi < v.k.len() {
        let b = v.k[bi] as i128; bcount += 1;
        let (lo_b, hi_b) = (lo - b, hi - b);
        let (mut jhi, mut jlo) = (n2l, n2l); let cvb = cv[bi];
        for i in 0..s1.k.len() {
            let a1 = s1.k[i] as i128; let thi = hi_b - a1; if thi < 0 { break; } let tlo = lo_b - a1;
            #[cfg(not(pre))] {
            while jhi > 0 && (s2.k[jhi - 1] as i128) > thi { jhi -= 1; }
            while jlo > 0 && (s2.k[jlo - 1] as i128) >= tlo { jlo -= 1; } }
            let row = &acc[(((c1[i] ^ cvb) & 0x18) | ((c1[i].wrapping_add(cvb)) & 7)) as usize * 16..][..16]; let mut fq: u128 = 0; let mut fqset = false;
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
    if prechk { eprintln!("PRECHK tested {} rejected {} violations {} maxreldiff {:.3e} dl {:.3e} vecmismatch {}", ntest, nrej, viol, maxrd, dl, vmis); }
    if baud { eprintln!("PREDROP {} clsviol {} byflag {:?} delta[nonpos,big,nofloat,floatpass,modq,sfa,sna,ssa,sfb,snb,ssb,opp_ok,sa_ok,sb_ok,presame,skipped] {:?}", predrop_n, clsviol, dfl, dlt); }
    let el = t0.elapsed().as_secs_f64(); eprintln!("FLAGGED {}", flagged); if skchk { eprintln!("SKIPCHK tested {} violations {}", skc + skst[2], skv + skst[3]); } #[cfg(stat)] { st_pr += skst[0]; st_pru += skst[1]; } if xchk { eprintln!("XCHK tested {} violations {}", xau.n, xau.v); } if bigchk { eprintln!("BIGCHK tested {} violations {}", bchk, bviol); } #[cfg(stat)] eprintln!("STAT words {} words_u {} iters {} pairs {} pairs_u {}", st_w, st_wu, st_it, st_pr, st_pru);
    println!("RESULT blocks {} hits {} floatpass {} modq {} nofloat {} big {} nonpos {} sameA(disc) {} sameA(nofloat) {} sameA(surv) {} sameB(disc) {} sameB(nofloat) {} sameB(surv) {} secs {:.2} hits/s {:.3e}", bcount, hits, fpass, modq, nofloat, big, nonpos, sfa, sna, ssa, sfb, snb, ssb, el, hits as f64 / el);
    println!("PRESAME {} SAMEPF in {} out {}", pre_same, sm_in, sm_out); println!("PF k {} in {} out {} rate {:.4}", pfk, pf_in, pf_out, pf_out as f64 / pf_in.max(1) as f64);
    println!("FILTER skipped {} opp_ok {} sa_ok {} sb_ok {} tcls {} n1w {}", skipped, opp_ok_n, sa_ok_n, sb_ok_n, tcls, n1w);
}
