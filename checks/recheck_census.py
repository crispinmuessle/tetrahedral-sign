"""Recheck of the two censuses in ../astra, written by Claude (Anthropic) on 2026-12-22.

For each of the two quartics this script
  1. lists every prime p <= 10^8 for which the quartic has four roots mod p, with the sign
     Legendre(radicand(r), p), and checks that the sign is the same at all four roots;
  2. checks that this list is exactly the list of primes in Astra's CSV file, with the same signs;
  3. checks every saved witness (one per prime): r is a root of the quartic mod p, the element
     a + b t + c t^2 + d t^3 lies in the ideal (p, t - r) and has norm +p or -p, and the rule holds:
        conductor 163:  sign = sign of the norm;
        conductor 61:   sign = Legendre((a - c)^2 + (b - d)^2, 3)   (totally real lift), and
                        Legendre(r^2 - 8, p) = sign * (sign of the norm)   (totally complex lift).

The CSV files cubic163.csv and cubic61.csv are inside ../astra/Tetrahedral-checks.zip. Unpack them
and pass their folder.
Usage: python3 recheck_census.py FOLDER_WITH_CSV      (needs cypari2; about one minute)
"""
import csv, os, sys
import cypari2

pari = cypari2.Pari(); pari.allocatemem(3 * 10**9, silent=True)
HI = 10**8
FOLDER = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))

# p^((m-1)/3) = 1 mod m is necessary for p to split in the cyclic cubic field of conductor m.
pari("""cens(m, f, rad, hi) = { my(L = List(), R, h, z);
  forprime(p = 2, hi,
    if(lift(Mod(p, m)^((m - 1)/3)) != 1, next);
    R = polrootsmod(f, p); if(#R != 4, next);
    z = 0; for(i = 1, 4, h = kronecker(lift(subst(rad, y, R[i])), p); if(i == 1, z = h, if(h != z, error(p))));
    if(z == 0, error(p)); listput(L, p*z));
  Vec(L) }""")
pari("nofilter(f, hi) = { my(c = 0); forprime(p = 2, hi, if(#polrootsmod(f, p) == 4, c++)); c }")

# conductor: (quartic, radicand of the octic, [f0, f1, f2, f3] of the quartic, CSV file)
FIELDS = {163: ("y^4-y^3-7*y^2+2*y+9", "y^2-8", [9, 2, -7, -1], "cubic163.csv"),
          61:  ("y^4-7*y^2-3*y+1", "y^3+3*y^2+y", [1, -3, -7, 0], "cubic61.csv")}


def norm(v, f):
    """Norm of v0 + v1 t + v2 t^2 + v3 t^3: determinant of multiplication by it on Z[t]."""
    m = [list(v)]
    for _ in range(3):
        r = m[-1]
        m.append([(r[i - 1] if i else 0) - r[3] * f[i] for i in range(4)])
    def det3(a):
        return (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
                + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]))
    return sum((-1)**j * m[0][j] * det3([[m[i][k] for k in range(4) if k != j] for i in range(1, 4)]) for j in range(4))


def leg(x, p):
    e = pow(x % p, (p - 1) // 2, p)
    return 1 if e == 1 else (-1 if e == p - 1 else 0)


for m, (f, rad, fc, name) in FIELDS.items():
    unfiltered = int(pari(f"nofilter({f}, 2*10^6)"))          # the prefilter loses nothing below 2*10^6
    v = [int(x) for x in pari(f"cens({m},{f},{rad},{HI})")]
    mine = {abs(x): (1 if x > 0 else -1) for x in v}
    assert unfiltered == sum(1 for p in mine if p <= 2 * 10**6)
    rows = bad = 0; seen = set(); counts = {}
    with open(os.path.join(FOLDER, name)) as fd:
        rd = csv.reader(fd); next(rd)
        for row in rd:
            p, s, r, a, b, c, d = map(int, row); rows += 1; seen.add(p)
            n = norm([a, b, c, d], fc); sg = 1 if n > 0 else -1
            ok = (mine.get(p) == s and abs(n) == p
                  and (r**4 + fc[3] * r**3 + fc[2] * r * r + fc[1] * r + fc[0]) % p == 0
                  and (a + r * (b + r * (c + r * d))) % p == 0)
            if m == 163:
                ok = ok and s == sg == leg(r * r - 8, p)
            else:
                u = {1: 1, 2: -1}.get(((a - c)**2 + (b - d)**2) % 3, 0)
                ok = ok and s == u == leg(r**3 + 3 * r * r + r, p) and leg(r * r - 8, p) == u * sg
            counts[(s, sg)] = counts.get((s, sg), 0) + 1
            bad += not ok
    print(f"conductor {m}: {len(mine)} primes <= 10^8 with four roots (sign +1: {sum(x > 0 for x in v)}, "
          f"-1: {sum(x < 0 for x in v)}); CSV rows {rows}; same primes: {seen == set(mine)}; rows failing a check: {bad}; "
          f"(sign, sign of norm) counts: {counts}")
