// selftests and cross-check dumps for k9.rs
use super::k9::*;
use super::*;

fn trunc(r: &mut Run, pmax: u64) {
    let n = r.c.pool.iter().filter(|&&p| p <= pmax).count();
    r.c.pool.truncate(n);
    r.c.plo.truncate(n);
    r.c.pup.truncate(n);
    r.c.psu.truncate(n + 1);
}
fn trunc_ctx(c: &mut Ctx, pmax: u64) {
    let n = c.pool.iter().filter(|&&p| p <= pmax).count();
    c.pool.truncate(n);
    c.plo.truncate(n);
    c.pup.truncate(n);
    c.psu.truncate(n + 1);
}
fn sethash(a: &[u64]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &p in a {
        h = (h ^ p).wrapping_mul(0x100000001b3);
    }
    h
}
fn old_enum(c: &Ctx, m: usize, list2: bool) -> (u64, u64) {
    let (mut n, mut h) = (0u64, 0u64);
    enum_sets(c, m, &mut |a: &[u64], xl, xh| {
        let lf = classify(c, a, xl, xh, list2);
        if (list2 && lf.l2) || (!list2 && (lf.one || lf.uq)) {
            n += 1;
            h = h.wrapping_add(sethash(a));
        }
    });
    (n, h)
}
fn rng(s: &mut u64) -> u64 {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *s >> 11
}
// sigma(Q) mod p^2 from BigInt N(Q), D(Q)
fn sig_mod(q: &[u64], p: u64) -> u64 {
    let (d, n) = dn(q);
    let p2 = BigInt::from(p * p);
    let dm = (&d % &p2).to_i64().unwrap();
    let nm = (&n % &p2).to_i64().unwrap();
    ((nm * modinv(dm, (p * p) as i64).unwrap()).rem_euclid((p * p) as i64)) as u64
}

pub fn selftest(pmax2: u64, pmax: u64, slice_first: u64) {
    let t0 = Instant::now();
    // ---- T1: Part I kernel on real kept leaves of one slice
    let mut r = new_run(7, false);
    r.first = r.c.pool.iter().position(|&p| p == slice_first);
    r.collect = Some(3000);
    r.run();
    println!("T1 slice first={} leaves={} kept={} noinv={} frac_surv={} (t={:.1}s)", slice_first, r.leaves, r.kept, r.noinv, r.fsurv, t0.elapsed().as_secs_f64());
    let got = r.got.clone();
    let realtgt: Vec<u32> = r.crt.qs.iter().map(|&q| q as u32).collect();
    let (mut inc_ok, mut inc_bad) = (0, 0);
    let (mut pl_ok, mut pl_bad, mut pl_skip) = (0, 0, 0);
    let (mut rb_ok, mut rb_bad) = (0, 0);
    let mut seed = 99u64;
    for (a, mask, prod) in &got {
        let f = r.ftab(*mask);
        // T1c: incremental production value = from-scratch reference
        if r.kern_ref(a, *mask, &f, &realtgt) == *prod {
            inc_ok += 1;
        } else {
            inc_bad += 1;
        }
        // T1: planted z ~ 2^100: targets tgt_q = sigma(A) + z^{-1} mod q^2
        let zz: u128 = ((rng(&mut seed) as u128) << 48 | rng(&mut seed) as u128) | 1;
        let mut tgt = realtgt.clone();
        let mut skip = false;
        for qi in 0..39 {
            if mask >> qi & 1 == 1 {
                continue;
            }
            let q = r.crt.qs[qi];
            let q2 = (q * q) as i64;
            if zz % q as u128 == 0 {
                skip = true;
                break;
            }
            let x: i64 = a.iter().map(|&p| r.crt.invp[qi][p as usize] as i64).sum::<i64>() % q2;
            let zi = modinv((zz % q2 as u128) as i64, q2).unwrap();
            tgt[qi] = ((x + zi) % q2) as u32;
        }
        if skip {
            pl_skip += 1;
            continue;
        }
        let s = r.kern_ref(a, *mask, &f, &tgt).unwrap();
        let tg64: Vec<u64> = tgt.iter().map(|&x| x as u64).collect();
        let (z0, _) = z0_exact(&r.crt, a, &tg64).unwrap();
        if (s <= 1u64 << 34 || s > u64::MAX - (1u64 << 21)) && z0 == BigInt::from(zz) {
            pl_ok += 1;
        } else {
            pl_bad += 1;
        }
        // T1b: real targets, u64 value vs exact frac(z0/M) 2^64: exact in [s, s + 2^21)
        if let Some(s) = prod {
            let (z0, mm) = z0_exact(&r.crt, a, &r.crt.qs.clone()).unwrap();
            let ex = ((z0 << 64u32).div_floor(&mm)).to_u64().unwrap();
            if ex.wrapping_sub(*s) < (1u64 << 21) {
                rb_ok += 1;
            } else {
                rb_bad += 1;
            }
        } else if z0_exact(&r.crt, a, &r.crt.qs.clone()).is_none() {
            rb_ok += 1;
        } else {
            rb_bad += 1;
        }
    }
    println!("T1c incremental kernel = reference: {} ok, {} bad", inc_ok, inc_bad);
    println!("T1 planted z: {} ok, {} bad, {} skipped", pl_ok, pl_bad, pl_skip);
    println!("T1b u64 frac vs exact CRT (and noinv vs exact): {} ok, {} bad", rb_ok, rb_bad);

    // ---- T2: pruned DFS = old enum_sets + classify, primes <= pmax, m = 7 (L1) and m = 6 (L2)
    for list2 in [false, true] {
        let m = if list2 { 6 } else { 7 };
        let mut r2 = new_run(m, list2);
        trunc(&mut r2, pmax2);
        r2.run();
        let mut c2 = ctx(9);
        trunc_ctx(&mut c2, pmax2);
        let (n, h) = old_enum(&c2, m, list2);
        println!("T2 primes<={} m={} list2={}: new kept={} hash={:016x} leaves={} | old kept={} hash={:016x} {}", pmax2, m, list2, r2.kept, r2.hash, r2.leaves, n, h, if n == r2.kept && h == r2.hash { "OK" } else { "MISMATCH" });
    }

    // ---- T3: Part II stabbing vs old full scan, primes <= pmax, every 250th family
    let fam2all = load_fams("prod/fam2_k9.txt");
    let fs: Vec<Vec<u64>> = fam2all.iter().step_by(250).map(|f| f.w.clone()).collect();
    {
        let mut c2 = ctx(9);
        trunc_ctx(&mut c2, pmax);
        let l1 = build_list(&c2, false);
        let mut sink = std::fs::OpenOptions::new().append(true).open("/dev/null").unwrap();
        let old = part23(&c2, &fs, &l1, false, &mut sink, true);
        let mut r3 = new_run(7, false);
        trunc(&mut r3, pmax);
        r3.fam = load_fams_from(&fs);
        r3.stab = Some(stab_for(&r3.fam, false, r3.c.zl));
        r3.run();
        println!("T3 partII primes<={} fams={} L1uQ={}: old window={} subset={} surv={} | new uq={} window={} subset={} surv={} {}", pmax, fs.len(), l1.len(), old.1, old.2, old.3, r3.uq, r3.win, r3.sub, r3.surv, if old.1 == r3.win && old.2 == r3.sub && l1.len() as u64 == r3.uq { "OK" } else { "MISMATCH" });
    }

    // ---- T4: Part III index vs reference (window + subset + BigInt sigma(Q) mod p^2), primes <= pmax, every 100th family
    let fam3all = load_fams("prod/fam3_k9.txt");
    let fs3: Vec<Vec<u64>> = fam3all.iter().step_by(100).map(|f| f.w.clone()).collect();
    {
        let mut c2 = ctx(9);
        trunc_ctx(&mut c2, pmax);
        let l2 = build_list(&c2, true);
        let s3 = ru(3001) + (E + c2.zl - 1) / c2.zl;
        let (mut win, mut p1, mut casc, mut ints) = (0u64, 0u64, 0u64, 0u64);
        for w in &fs3 {
            let (dw, nw) = dn(w);
            let sl: u128 = (&nw * BigInt::from(E)).div_floor(&dw).to_u128().unwrap();
            let su = sl + 1;
            for (xl, xh, a) in &l2 {
                let (xl, xh) = (*xl, *xh);
                if !a.iter().all(|p| w.binary_search(p).is_ok()) {
                    continue;
                }
                if sl > xh && xl * (sl - xh) >= E * E {
                    continue;
                }
                if (xh + s3) * su.saturating_sub(xl) < E * E {
                    continue;
                }
                win += 1;
                let q: Vec<u64> = w.iter().cloned().filter(|p| !a.contains(p)).collect();
                let pm = *a.last().unwrap();
                if sig_mod(&q, pm) != pm {
                    continue;
                }
                p1 += 1;
                if a.iter().all(|&p| sig_mod(&q, p) == p % (p * p) || (p == 2 && sig_mod(&q, 2) == 2)) {
                    casc += 1;
                    let (da, na) = dn(a);
                    let (dq, nq) = dn(&q);
                    if int_iii(&da, &na, &dq, &nq).is_some() {
                        ints += 1;
                    }
                }
            }
        }
        let mut r4 = new_run(6, true);
        trunc(&mut r4, pmax);
        r4.fam = load_fams_from(&fs3);
        r4.build_idx3();
        r4.run();
        println!("T4 partIII primes<={} fams={} L2={}: ref window&subset={} p1pass={} cascade={} int={} | new kept={} lookups={} p1pass={} cascade={} surv={} {}", pmax, fs3.len(), l2.len(), win, p1, casc, ints, r4.kept, r4.look, r4.p1pass, r4.casc, r4.surv, if p1 == r4.p1pass && casc == r4.casc && l2.len() as u64 == r4.kept { "OK" } else { "MISMATCH" });
    }

    // ---- T5: planted integral instances for int_ii and int_iii
    let (mut ok2, mut bad2, mut ok3, mut bad3) = (0, 0, 0, 0);
    for _ in 0..20000 {
        let u = BigInt::from(rng(&mut seed) % 1_000_000_000 + 3001);
        let z = BigInt::from(rng(&mut seed) % 1_000_000_000_000 + 1_000_000);
        // int_iii: kp = f u z, k = fp u z + f (u + z)
        let f = BigInt::from(rng(&mut seed) % 1_000_000 + 2);
        let fp = BigInt::from(rng(&mut seed) % 1_000_000 + 1);
        let kp = &f * &u * &z;
        let k = &fp * &u * &z + &f * (&u + &z);
        match int_iii(&f, &fp, &k, &kp) {
            Some((a, b)) if (a == u && b == z) || (a == z && b == u) => ok3 += 1,
            _ => bad3 += 1,
        }
        // int_ii: g'z + g = h u, h'u + h = g z.  h free; g' = -h z^{-2} (mod u) + u t; g = h u - g' z; h' = (g z - h)/u
        let h = BigInt::from(rng(&mut seed) % 1_000_000_000_000 + 1) * BigInt::from(1_000_000_000_000u64);
        let ui = u.to_i64().unwrap();
        let zi2 = modinv(((&z * &z) % &u).to_i64().unwrap(), ui);
        if zi2.is_none() {
            continue;
        }
        let gp = BigInt::from(((-(&h % &u).to_i64().unwrap() as i128 * zi2.unwrap() as i128).rem_euclid(ui as i128)) as i64) + &u * BigInt::from(rng(&mut seed) % 1000);
        let g = &h * &u - &gp * &z;
        if !g.is_positive() || gp.is_zero() {
            continue;
        }
        let num = &g * &z - &h;
        let (hp, rem) = num.div_rem(&u);
        if !rem.is_zero() || !hp.is_positive() {
            bad2 += 1;
            continue;
        }
        match int_ii(&g, &gp, &h, &hp) {
            Some((a, b)) if a == u && b == z => ok2 += 1,
            None if &g * &h - &gp * &hp <= BigInt::zero() => ok2 += 1, // dd <= 0: not a valid instance
            _ => bad2 += 1,
        }
    }
    println!("T5 planted int_ii: {} ok, {} bad; int_iii: {} ok, {} bad", ok2, bad2, ok3, bad3);

    // ---- T6: planted window membership through the stabbing structure (fake families with S = x + 1/x - tiny)
    let mut r6 = new_run(7, false);
    let (mut ok6, mut bad6) = (0, 0);
    let mut fakes: Vec<Fam> = Vec::new();
    let mut xs: Vec<(u128, u128)> = Vec::new();
    for (a, _, _) in got.iter().take(2000) {
        // exact sigma(A) and S = sigma(A) + 1/sigma(A) - 2^-34
        let (d, n) = dn(a);
        let num = &n * &n + &d * &d; // S = (n^2 + d^2)/(n d) - 2^-34
        let den = &n * &d;
        let sl: u128 = ((&num * BigInt::from(E)).div_floor(&den) - BigInt::from(E >> 34)).to_u128().unwrap();
        let sf = num.to_f64().unwrap() / den.to_f64().unwrap() - (1.0 / (1u64 << 34) as f64);
        let xl: u128 = (&n * BigInt::from(E)).div_floor(&d).to_u128().unwrap();
        xs.push((xl, xl + 1));
        fakes.push(Fam { w: a.clone(), sl, su: sl + 1, sf, bits: [0; 7], c3: 0 });
    }
    let st = stab_for(&fakes, false, r6.c.zl);
    let e1 = (E + r6.c.zl - 1) / r6.c.zl;
    let e2: u128 = E >> 30;
    for (i, &(xl, xh)) in xs.iter().enumerate() {
        let fm = &fakes[i];
        let exact_in = !(fm.sl > xh && xl * (fm.sl - xh) >= E * E) && (xh + e1) * (fm.su.saturating_sub(xl) + e2) >= E * E;
        if exact_in && st.query(xl).contains(&(i as u32)) {
            ok6 += 1;
        } else {
            bad6 += 1;
        }
    }
    r6.fam = fakes;
    println!("T6 planted window members found by the stabbing structure: {} ok, {} bad", ok6, bad6);
    println!("selftest done t={:.1}s", t0.elapsed().as_secs_f64());
}

pub fn load_fams_from(ws: &[Vec<u64>]) -> Vec<Fam> {
    let tmp = format!("logs/.k9fams_{}.txt", std::process::id());
    let mut o = std::fs::File::create(&tmp).unwrap();
    for w in ws {
        writeln!(o, "{}", w.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(",")).unwrap();
    }
    drop(o);
    let v = load_fams(&tmp);
    let _ = std::fs::remove_file(&tmp);
    v
}

// slicecmp F: full pool, first odd prime F: new DFS vs old enum_sets (run with TOPJ = pool index of F)
pub fn slicecmp(first: u64, list2: bool) {
    let m = if list2 { 6 } else { 7 };
    let mut r = new_run(m, list2);
    let fj = r.c.pool.iter().position(|&p| p == first).unwrap();
    assert_eq!(std::env::var("TOPJ").ok().map(|s| s.parse::<usize>().unwrap()), Some(fj), "set TOPJ={}", fj);
    let t0 = Instant::now();
    r.first = Some(fj);
    r.run();
    let t1 = t0.elapsed().as_secs_f64();
    let c = ctx(9);
    let (n, h) = old_enum(&c, m, list2);
    println!("slicecmp first={} m={}: new kept={} hash={:016x} leaves={} t={:.1}s | old kept={} hash={:016x} t={:.1}s {}", first, m, r.kept, r.hash, r.leaves, t1, n, h, t0.elapsed().as_secs_f64() - t1, if n == r.kept && h == r.hash { "OK" } else { "MISMATCH" });
}

// gpdump F STRIDE FILE: kept leaves of the slice with first odd prime F (every STRIDE-th), for check_part1.gp;
// prints the production noinv / frac_surv counts on the dumped sets.
pub fn gpdump(first: u64, stride: usize, file: &str) {
    let mut r = new_run(7, false);
    r.first = r.c.pool.iter().position(|&p| p == first);
    r.collect = Some(usize::MAX);
    r.cstride = stride as u64;
    r.run();
    let mut o = std::io::BufWriter::new(std::fs::File::create(file).unwrap());
    let (mut n, mut noinv, mut fs) = (0, 0, 0);
    for (a, _, p) in r.got.iter() {
        n += 1;
        match p {
            None => noinv += 1,
            Some(s) => {
                if *s <= 1u64 << 34 || *s > u64::MAX - (1u64 << 21) {
                    fs += 1;
                }
            }
        }
        writeln!(o, "{}", a.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(",")).unwrap();
    }
    println!("gpdump first={} kept={} dumped={} noinv={} frac_surv={}", first, r.kept, n, noinv, fs);
}

// probe: time one p12 or p3 shard (no output files)
pub fn probe(kind: &str, nsh: usize, sh: usize) {
    let t0 = Instant::now();
    let three = kind == "p3";
    let mut r = if three { new_run(6, true) } else { new_run(7, false) };
    r.fam = load_fams(if three { "prod/fam3_k9.txt" } else { "prod/fam2_k9.txt" });
    if three {
        r.build_idx3();
    } else {
        let st = stab_for(&r.fam, false, r.c.zl);
        println!("stab segs={} list={}", st.ends_len(), st.total());
        r.stab = Some(st);
    }
    println!("setup t={:.1}s", t0.elapsed().as_secs_f64());
    let t1 = Instant::now();
    r.shard = Some((nsh, sh));
    r.run();
    println!(
        "probe {} shard={}/{} leaves={} kept={} noinv={} fsurv={} uq={} win={} sub={} look={} p1pass={} casc={} surv={} t={:.1}s",
        kind, sh, nsh, r.leaves, r.kept, r.noinv, r.fsurv, r.uq, r.win, r.sub, r.look, r.p1pass, r.casc, r.surv, t1.elapsed().as_secs_f64()
    );
    for l in &r.lines {
        println!("{}", l);
    }
}
