# Two central Frobenius tests for the binary tetrahedral group

The conductor-163 norm criterion was proposed by Claude. This package contains my independent calculation, a second example with a finite local factor, and an exhaustive check of the minimum by octic discriminant. No claim of priority is made.

## Reproduction

Use PARI/GP 2.17.2 and standard Python 3 in the unpacked directory.

```
gp -fq -s 256M fields.gp
gp -fq minimum.gp
python3 audit.py
gp -fq -s 256M
```

In the last GP session run

```
read("census.gp")
census(163,2,10^8,"fresh163.csv")
census(61,2,10^8,"fresh61.csv")
```

Use fresh file names since GP appends. The bounds are inclusive. The CSVs record one witness per prime. Each row gives the rational prime, central sign, a root r of the quartic, then the coefficients a,b,c,d of an algebraic integer in the ideal (p,t-r) with absolute norm p. The census tests all four roots. The initial filter uses splitting in the cyclic cubic of prime conductor m, equivalent to p^((m-1)/3) = 1 modulo m for unramified p. Full splitting then means four distinct quartic roots because both quartic power bases are maximal. The class-group checks in fields.gp are separate from the sign calculation.

| Cubic conductor | Octic signature | Positive | Negative | Total |
|---|---|---:|---:|---:|
| 163 | (0,4) | 240066 | 240043 | 480109 |
| 61 | (8,0) | 239899 | 239897 | 479796 |
| 61 | (0,4) | 239762 | 240034 | 479796 |

For 163 the quartic is t^4-t^3-7t^2+2t+9. The octic radicand is t^2-8. The alternative -(t+2) has the same square class. All four primes above p are principal and the signed norm divided by p is the sign. For 61 the quartic is t^4-7t^2-3t+1. The real radicand is t^3+3t^2+t = 3/(8-t^2). The complex radicand is t^2-8. The CSV records the real sign. The complex sign is the real sign times the sign of the norm. The original GP run computed the complex sign at each root and compared it with that product. The real and complex radicands multiply to -3. The norm reduces to 1 mod 3 for generators prime to 3, hence its sign is the character of p mod 3. The consolidated census.gp checks both lifts directly. The separate audit.py recomputes the signs and multiplication determinants for each saved witness. Use census.gp for exhaustive prime enumeration.

## Why the local factor works

The central involution survives on the octic fixed by a subgroup of order three. For primes splitting completely in the A4 closure, restricting Frobenius to this octic over its quartic subfield detects the sign. For either quartic, the norm of the generator has absolute value p. By global reciprocity the sign is the product of local characters at ramified places evaluated on that generator. Complexification at all four real embeddings contributes the sign of the norm. For the real lift there is no infinite factor.

In the conductor-61 case there is a single finite ramified prime of the octic over the quartic, above 3. It has residue field F9 since the reduction of the quartic is (t^2+1)^2. The relative discriminant has norm 9. The quadratic extension is tame there, so its character on units is the residue quadratic character. With i^2=-1 the residue is (a-c)+(b-d)i, and its norm to F3 is (a-c)^2+(b-d)^2. This gives +1 when exactly one difference vanishes mod 3, and -1 when neither does. Both cannot vanish for p different from 3. A rational congruence on p alone cannot detect the center since the commutator subgroup of SL(2,3) is Q8. The two central elements agree in every abelian quotient, so Chebotarev in the compositum with a cyclotomic field gives both signs even in the progression 1 mod m for any m.

## Why the octic discriminant is minimal for finite ramification over M

Write D for the absolute quartic field discriminant. Every binary tetrahedral closure has totally real A4 quotient M because complex conjugation has order at most two. A quartic subfield has no proper intermediate subfield, since a point stabilizer in A4 is maximal. If a finite prime ramifies in the central quadratic extension over M then its inertia contains the central involution. This element survives in the octic quadratic extension of the quartic at every prime above that rational prime. The relative discriminant therefore has norm at least 3, since dyadic quadratic ramification has discriminant exponent at least 2. Thus an octic discriminant at most 3^6 times 61^4 forces D below 60000 by the discriminant tower formula.

Here is the complete polynomial search in minimum.gp. Orthogonally project the quartic integer lattice away from (1,1,1,1). Its covolume is sqrt(D)/2 since 1 is primitive and has length 2. A ball of radius 6.2 in dimension three has volume greater than 8 times that covolume. By Minkowski it contains a nonzero projected lattice point. Translate a lift by an integer and change sign to give trace 0, 1 or 2. The sum of the four squared embeddings is at most 6.2^2+1 < 40. The lift generates the field. For the coefficients of X^4+aX^3+bX^2+cX+d, the second Newton identity gives -20 <= b <= 1. AM-GM gives |c| <= 4(40/3)^(3/2) < 195 and |d| <= 100. The exact discriminant filter uses 27 disc = 4I^3-J^2 for the classical quartic invariants. The search keeps irreducible totally real A4 polynomials and computes the field discriminants. The 15 qualifying polynomials yield only D = 163^2 and 183^2. This enumeration avoids reliance on conditional class group bounds.

For the 163 quartic, a rational prime other than 163 is unramified, so ramification at every quartic prime above it contributes at least 2^4 to the relative discriminant norm. At 163 it contributes at least 163. Thus the octic discriminant would be at least 16 times 163^4, above the candidate. For the 183 quartic the prime over 3 has norm 9, the prime 61 contributes at least 61 if ramified, and elsewhere the same fourth-power bound holds. The relative minimum 9 is attained by both displayed lifts.

## References for context

- S. Rubinstein-Salzedo, Invariants for A4 fields and the Cohen-Lenstra heuristics, arXiv:1210.2773, Theorem 5.5 and section 6. The latter works with the same 163 quartic and different twists.
- J. S. Milne, Class Field Theory, V, Theorem 5.3 and Example 5.4, for the reciprocity law.
- A. R. Booker, M. Lee and A. Strömbergsson, Twist-minimal trace formulas and the Selberg eigenvalue conjecture, doi:10.1112/jlms.12349, Table 1.
- LMFDB 4.4.26569.1, 8.0.705911761.1, 2.163.8t12.a.a, 4.4.33489.1, 8.0.10093618089.1. The last entry describes the complex lift at cubic conductor 61.
