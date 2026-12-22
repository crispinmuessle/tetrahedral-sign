"""A 24-cell (binary tetrahedral, SL(2,3)) analogue of the quaternion sign: numerical test.

Written by Claude (Anthropic) on 2026-12-21 for Crispin Muessle's quaternion-sign project.
Tested numerically only. The argument sketched below is standard class field theory and has
NOT been written out as a proof or checked by anyone else. No claim of novelty.

Setting.  K3 = a cyclic cubic field whose 2-class group is (2,2).
          M  = its Hilbert 2-class field, degree 12 over Q, Galois group A4 (rotations of the tetrahedron).
          K4 = a quartic subfield of M (four conjugate ones); K6 = a sextic subfield of M containing K3.
          L  = a quadratic extension of M, unramified at all finite primes, with Gal(L/K3) = Q8 and
               Gal(L/Q) = SL(2,3), the group of the 24 corners of the 24-cell.
A prime p that splits completely in M has a Frobenius in Gal(L/M) = {+1, -1}: its SIGN.

Rule tested.  Let P be a prime of K4 above p.
   type "complex" (L totally complex; K4 has odd class number and narrow class number 2 mod 4):
        sign(p) = +1  iff  an odd power of P has a generator of positive norm.
        For conductor 163 (K4 = Q(t), t^4 - t^3 - 7t^2 + 2t + 9 = 0, class number 1, Z[t] maximal):
        exactly one of p, -p is a norm N(a + bt + ct^2 + dt^3), and sign(p) = +1 iff it is +p.
   type "real" (L totally real; K4 has class number 2 mod 4):
        sign(p) = +1  iff  an odd power of P is principal.
Why: K8 = fixed field of C3 in the cyclic group C6 = Gal(L/K4) is a quadratic extension of K4 that is
unramified at every finite prime, so it belongs to a character of the narrow class group of K4.

The sign itself is computed independently of K4, as in the repo's theorem_Q8.py: K6/K3 is an unramified
quadratic extension whose narrow 2-class group is cyclic of order 4, L is its narrow Hilbert 2-class field,
and sign(p) = +1 iff the narrow class of a prime of K6 above p has odd order.

Only "clean" fields are tested: narrow 2-class group of K6 equal to (4) and of K4 equal to (2).

Usage: python3 check_24cell.py [FMAX] [NPR]     (defaults 6000 and 100; needs cypari2)
"""
import sys, json, time
import cypari2

pari = cypari2.Pari(); pari.allocatemem(2 * 10**9, silent=True)
FMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
NPR = int(sys.argv[2]) if len(sys.argv) > 2 else 100

pari('cub(f) = my(v = polsubcyclo(f, 3)); if(type(v) == "t_POL", [v], v)')
pari("two(c) = my(v = List()); for(i = 1, #c, if(c[i] % 2 == 0, listput(v, 2^valuation(c[i], 2)))); Vec(v)")
pari("s4(p) = my(e = bnrisprincipal(n4, idealprimedec(k4, p)[1], 0)); if(e[i4] % 2, -1, 1)")
pari("s6(p) = my(e = bnrisprincipal(n6, idealprimedec(k6, p)[1], 0)[i6] % 4); if(e == 0, 1, if(e == 2, -1, 0))")


def survey(fmax, npr):
    res = []
    for f in range(7, fmax):
        for P in pari(f"cub({f})"):
            if int(pari(f"nfdisc({P})")) != f * f: continue
            pari(f"k3 = bnfinit(subst({P}, x, y), 1); 1")
            if [int(c) for c in pari("two(k3.cyc)")] != [2, 2]: continue
            pari("m = polredbest(bnrclassfield(bnrinit(k3, 1), 2, 2)); 1")
            assert int(pari("poldegree(m)")) == 12
            pari("q4 = polredabs(nfsubfields(m, 4)[1][1]); k4 = bnfinit(q4, 1); n4 = bnrinit(k4, [1, [1,1,1,1]]); 1")
            pari("q6 = subst(polredabs(nfsubfields(m, 6)[1][1]), x, y); k6 = bnfinit(q6, 1); n6 = bnrinit(k6, [1, [1,1,1,1,1,1]]); 1")
            rec = dict(f=f, cubic=str(P), quartic=str(pari("q4")),
                       cl2_K4=[int(c) for c in pari("two(k4.cyc)")], narrow_cl2_K4=[int(c) for c in pari("two(n4.cyc)")],
                       cl2_K6=[int(c) for c in pari("two(k6.cyc)")], narrow_cl2_K6=[int(c) for c in pari("two(n6.cyc)")])
            if rec["narrow_cl2_K6"] == [4] and rec["narrow_cl2_K4"] == [2]:
                rec["type"] = "real" if rec["cl2_K6"] == [4] else "complex"
                pari("i4 = 0; for(i = 1, #n4.cyc, if(n4.cyc[i] % 2 == 0, i4 = i)); i6 = 0; for(i = 1, #n6.cyc, if(n6.cyc[i] % 2 == 0, i6 = i)); 1")
                n = ok = plus = 0; p = 2
                while n < npr:
                    p = int(pari.nextprime(p + 1))
                    if f % p == 0 or int(pari(f"#polrootsmod(m, {p})")) != 12: continue
                    a = int(pari(f"s6({p})")); b = int(pari(f"s4({p})"))
                    n += 1; ok += (a == b and a != 0); plus += (a == 1)
                rec.update(primes=n, agree=ok, plus=plus, largest_prime=p)
            res.append(rec)
    return res


def conductor_163(bound):
    """p or -p as a norm from Z[t], against the sign from K6, for every prime below bound that splits completely in M."""
    pari("k3 = bnfinit(y^3 + y^2 - 54*y - 169, 1); m = polredbest(bnrclassfield(bnrinit(k3, 1), 2, 2)); 1")
    pari("k4 = bnfinit(x^4 - x^3 - 7*x^2 + 2*x + 9, 1); 1")
    pari("q6 = subst(polredabs(nfsubfields(m, 6)[1][1]), x, y); k6 = bnfinit(q6, 1); n6 = bnrinit(k6, [1, [1,1,1,1,1,1]]); i6 = 1; 1")
    assert [int(c) for c in pari("n6.cyc")] == [4] and int(pari("k4.no")) == 1 and int(pari("k4.index")) == 1
    assert all(int(u) == 1 for u in pari("vector(#k4.fu, i, nfeltnorm(k4, k4.fu[i]))"))   # every unit has norm +1
    pari("ns(p) = sign(nfeltnorm(k4, bnfisprincipal(k4, idealprimedec(k4, p)[1])[2]))")
    n = ok = plus = 0; p = 2; first = []
    while True:
        p = int(pari.nextprime(p + 1))
        if p > bound: break
        if p == 163 or int(pari(f"#polrootsmod(m, {p})")) != 12: continue
        a = int(pari(f"s6({p})")); b = int(pari(f"ns({p})"))
        n += 1; ok += (a == b); plus += (a == 1)
        if len(first) < 8: first.append((p, a, str(pari(f"lift(bnfisintnorm(k4, {a * p})[1])"))))
    return n, ok, plus, first


if __name__ == "__main__":
    t0 = time.time()
    n, ok, plus, first = conductor_163(400000)
    print(f"conductor 163: {n} primes below 400000 split completely in M; sign +1 for {plus}; rule correct for {ok} of {n}")
    for p, s, el in first: print(f"   p = {p}: sign {s:+d}, {s * p} = N({el})")
    res = survey(FMAX, NPR)
    clean = [r for r in res if "type" in r]
    print(f"cyclic cubic fields with 2-class group (2,2), conductor < {FMAX}: {len(res)}; clean: {len(clean)} "
          f"(real {sum(r['type'] == 'real' for r in clean)}, complex {sum(r['type'] == 'complex' for r in clean)})")
    print(f"tests: {sum(r['primes'] for r in clean)}, rule correct: {sum(r['agree'] for r in clean)}, sign +1: {sum(r['plus'] for r in clean)}")
    out = sys.argv[3] if len(sys.argv) > 3 else None
    if out: json.dump(res, open(out, "w"), indent=1)
    print(round(time.time() - t0), "s")
