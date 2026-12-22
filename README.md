# The tetrahedral sign of a prime

Two rules, found by computer and tested by computer, for the "sign" of a prime in a number field
whose Galois group is the binary tetrahedral group SL(2,3). This is the group of the 24 corners of
the 24-cell, in the same way that the quaternion group of
[quaternion-sign](https://github.com/crispinmuessle/quaternion-sign) is the group of the 8 corners
of the 16-cell.

**By Crispin Muessle.** Found with AI assistance; see [How this was made](#how-this-was-made).

**Status: rule 1 is machine-checked in Lean; rule 2 is tested by computer, with a proof on paper
that no specialist has checked.** [`TetrahedralSign.lean`](TetrahedralSign.lean) proves rule 1 in
the form "for an odd prime p modulo which the quartic has four roots, and p = s·N(a + bu + cu² +
du³) with s = ±1 and u = t + 2, the number −(β + 2) is a square modulo p for every root β exactly
when s = +1" (theorem `TetrahedralSign.rule1`). The file builds with Lean 4 and Mathlib on GitHub
(see the "Lean check" workflow), with no `sorry` and only the three standard axioms. Two things
are not in Lean: that −(β + 2) being a square is the same as the Frobenius sign defined below (a
computed field fact, see [`note/proof.md`](note/proof.md)), and that every such prime is ± a norm.
Rule 2 and the general statement are not formalized. Nothing here is claimed to be new; see
[Is this new?](#is-this-new)

![The 24-cell: the 24 unit quaternions of the binary tetrahedral group, drawn as a glass model](figures/24-cell.png)

*The 24-cell, projected from four dimensions. Its 24 corners are the elements of the binary
tetrahedral group SL(2,3) written as unit quaternions: the eight large balls are the quaternion
group ±1 (cream), ±i (teal), ±j (orange), ±k (violet), and the sixteen small pink balls are
(±1 ± i ± j ± k)/2. The 96 edges join corners at distance 1; blue edges run between two pink
corners, gold edges between a pink corner and a quaternion-group corner. The sign of a prime is
its Frobenius in the centre {+1, −1}, the two cream balls. The picture shows the group, not the
rule or its proof. Rendered by Claude (Anthropic) in Blender, 21 December 2026; script in
[`figures/render_24cell.py`](figures/render_24cell.py).*

## The sign

Take a quartic polynomial whose splitting field M has Galois group A₄ (the rotations of a
tetrahedron, degree 12) and a field L of degree 2 over M with Gal(L/ℚ) = SL(2,3). A prime p for
which the quartic has four roots mod p splits completely in M, and its Frobenius in
Gal(L/M) = {±1} is what this repository calls the **sign** of p.

Concretely, in both examples below L is the splitting field of K₄(√w), where K₄ = ℚ(t) is the
quartic field and w is an element of it, and the sign of p is +1 exactly when w(r) is a square
mod p. Here r is any of the four roots of the quartic mod p; all four give the same answer.

No congruence on p alone can give the sign: the commutator subgroup of SL(2,3) is the quaternion
group, which contains the centre, so +1 and −1 look the same in every abelian quotient.

## Rule 1: conductor 163, no congruence at all

K₄ = ℚ(t) with t⁴ − t³ − 7t² + 2t + 9 = 0 and w = t² − 8. Here L is totally complex and is
unramified over M at every finite prime; M is the Hilbert 2-class field of the cyclic cubic field
of conductor 163.

> For a prime p for which the quartic has four roots mod p, exactly one of p and −p is a norm
> N(a + bt + ct² + dt³) with integers a, b, c, d. The sign of p is +1 exactly when it is +p.

| p | sign | as a norm |
|---|---|---|
| 599 | +1 | 599 = N(7 − 2t) |
| 751 | +1 | 751 = N(t² − 5t − 7) |
| 241 | −1 | −241 = N(t³ − 6t − 2) |
| 647 | −1 | −647 = N(−t² + 4t + 8) |

## Rule 2: conductor 61, a remainder mod 3

K₄ = ℚ(t) with t⁴ − 7t² − 3t + 1 = 0 and w = t³ + 3t² + t. Here L is totally real, the splitting
field of x⁸ − 51x⁶ + 99x⁴ − 54x² + 9, and is ramified over M only above 3.

> For a prime p for which the quartic has four roots mod p, write p or −p as a norm
> N(a + bt + ct² + dt³). The sign of p is +1 exactly when (a − c)² + (b − d)² ≡ 1 (mod 3), that
> is, when exactly one of a − c and b − d is divisible by 3. It is −1 when neither is.

| p | sign | as a norm | a − c, b − d |
|---|---|---|---|
| 233 | +1 | −233 = N(4 − 5t − t² + t³) | 5, −6 |
| 419 | −1 | −419 = N(−4 − 4t + t³) | −4, −5 |

The same quartic has a second, totally complex field of this kind (w = t² − 8). Its sign is the
sign above multiplied by the sign of the norm.

## The general statement behind rule 1

Let K₃ be a cyclic cubic field whose 2-class group is (2,2), M its Hilbert 2-class field (Galois
group A₄ over ℚ), K₄ a quartic subfield of M, and L a quadratic extension of M, unramified at all
finite primes, with Gal(L/K₃) the quaternion group and Gal(L/ℚ) = SL(2,3). Let p split completely
in M and let P be a prime of K₄ above p.

- If L is totally complex: the sign of p is +1 exactly when an odd power of P has a generator of
  positive norm.
- If L is totally real: the sign of p is +1 exactly when an odd power of P is principal.

Why this should be true, in brief. The subgroup of SL(2,3) that fixes K₄ is cyclic of order 6.
The fixed field K₈ of its subgroup of order 3 is a quadratic extension of K₄ on which the central
element −1 acts nontrivially, so the Frobenius of P in Gal(K₈/K₄) is the sign of p. K₈/K₄ is
unramified at every finite prime, so it belongs to a character of order 2 of the narrow class
group of K₄, and that character is what the two statements describe. There is no congruence
because there is no finite ramification. In rule 2 there is ramification above 3, where the
residue field has 9 elements, and the local term there is the quadratic character of
(a − c) + (b − d)i in that field, with i² = −1.

This is a sketch. For the two explicit rules above, a proof is written out in
[`note/proof.md`](note/proof.md). For the general statement it has not been written out.

## What has been checked

| Statement | Check | By |
|---|---|---|
| Rule 1 | 2,774 of 2,774 primes below 400,000. The sign is computed without K₄, from a class group in a sextic subfield of M. | Claude, [`checks/check_24cell.py`](checks/check_24cell.py) |
| Rule 1 | 480,109 of 480,109 primes below 10⁸, all four roots, with the sign from w = t² − 8. | Astra, [`astra/census.gp`](astra/census.gp) |
| Rule 2, both fields | 479,796 of 479,796 primes below 10⁸, all four roots. | Astra, [`astra/census.gp`](astra/census.gp) |
| Astra's two lists | Recomputed on 2026-12-22: the lists of primes below 10⁸ are complete, the signs agree, and each saved generator (one per prime) has the stated norm and satisfies the rule. No exception in 959,905 rows. | Claude, [`checks/recheck_census.py`](checks/recheck_census.py) |
| Rule 2 | 2,158 primes below 300,000, with 8,632 generators including unit multiples. | Claude (script not included) |
| General statement | 8,500 of 8,500 tests: 100 primes for each of the 85 fields K₃ of conductor below 6,000 in the clean case (25 real, 60 complex). Ten further fields with larger narrow 2-class groups were not tested. | Claude, [`checks/check_24cell.py`](checks/check_24cell.py), [`checks/survey_6000.json`](checks/survey_6000.json) |
| Field data | Both quartics have class number 1 and narrow class number 2, every unit has norm +1, and the three octic fields have Galois closure SL(2,3) with the signatures and discriminants stated. | Astra, [`astra/fields.gp`](astra/fields.gp); recomputed by Claude |

Not checked, or not done:

- The proof of rules 1 and 2 in [`note/proof.md`](note/proof.md) was written on 2026-12-22 and
  reviewed step by step by Astra, which found no error. It rests on computed facts about the two
  fields and has not been checked by a specialist.
- The general statement has no written proof. The sketch above was read and accepted by Astra,
  which added two points (the 2-class group of K₄ injects into that of M, and L is unique). That
  is a second AI system agreeing, not a proof.
- Astra states that the fields of rule 2 have the smallest octic discriminant, 3⁶·61⁴, among fields
  of this kind with finite ramification over M ([`astra/README.md`](astra/README.md),
  [`astra/minimum.gp`](astra/minimum.gp)). This has not been checked by anyone else.
- Lean checks rule 1 as an arithmetic statement ([`TetrahedralSign.lean`](TetrahedralSign.lean),
  built on GitHub on 2026-12-22 with Lean 4 v4.38.0-rc2 and Mathlib, no errors, no `sorry`): for
  an odd prime p modulo which the quartic has four roots and p = ±N(a + bu + cu² + du³), u = t + 2,
  the number β² − 8 is a square modulo p for every root β exactly when the norm is +p
  (`rule1_norm`; N is the norm of the ring ℤ[X]/(g), g the quartic of u). Lean also checks that
  β² − 8 and −(β + 2) have the same square class. The four roots may repeat in the Lean statement,
  so it also holds for p = 163 (−163 is a norm, and the number is not a square); reading the
  square class as a Frobenius sign needs four distinct roots, p ≠ 163. Lean does not check that
  this square class is the Frobenius sign, that every such prime is ± a norm, or that ℤ[X]/(g) is
  the ring of integers of K₄; those rest on the computed field facts in the proof note. Rule 2
  and the general statement are not formalized.
- Not checked by a specialist in algebraic number theory.

## Is this new?

No claim of novelty is made.

- The fields are known. The conductor-163 quartic is in the LMFDB (4.4.26569.1; Artin
  representation 2.163.8t12.a.a), and S. Rubinstein-Salzedo (arXiv:1210.2773) works with the same
  quartic and builds SL(2,3) fields above it. That paper states no rule for how primes split.
- Both rules are direct consequences of class field theory, in the spirit of H. Cohn's
  "Quaternionic compositum genus" (1979) and of the rule in quaternion-sign.
- Neither rule was found in print, by Claude or by Astra. The search was short, specialists may
  well know these rules, and "not found" is all that is claimed. If you know a reference, please
  open an issue.

## How this was made

Crispin Muessle conceived and directed this project. After the quaternion-sign project, which grew
out of his question about four-dimensional shapes, he asked whether the rule found there has an
analogue for the 24-cell, had two AI systems work on it and check each other, and decided what was
published.

Within the project, the statements were found and the computations run by the AI systems:

- Claude (Anthropic) found rule 1 and the general statement on 2026-12-21, gave the sketch of the
  reason, wrote and ran `checks/check_24cell.py`, rechecked Astra's lists, wrote out the
  proof in `note/proof.md`, and wrote the Lean file apart from Astra's part named below,
  including the formal proof of rule 1.
- GPT-6.3 Astra (OpenAI) checked rule 1 independently with its own formula for the sign
  (w = t² − 8) up to 10⁸, added the two points to the argument, found rule 2 and the explanation
  of its remainder mod 3 (the local argument that the proof note writes out), and made the
  minimality statement. It reviewed the proof note, found the polynomial identity behind
  `sign_well_defined`, proposed the elementary route by which the Lean file proves rule 1 (two
  integral forms, Jacobi reciprocity on their leading minors, a four-square identity), and wrote
  the Lean text of the first sections of part 3 (up to `sign_of_certificate`), which Claude typed
  in from Astra's output. Astra then reviewed the final Lean statement, found it faithful, pointed
  out that it also covers p = 163, and supplied the Lean proofs that the determinant used for the
  norm is the algebra norm (`normU_Z`, `normU_Q`) and that the two forms of the square test agree
  (`w_square_iff`). Astra's files are in
  [`astra/`](astra/) exactly as Astra wrote them.
- Computations were done with PARI/GP.

## Files

- [`note/proof.md`](note/proof.md): the proof of rules 1 and 2.
- [`TetrahedralSign.lean`](TetrahedralSign.lean): the Lean file (Lean 4 with Mathlib).
- [`checks/`](checks/): Claude's scripts and the survey table. They need Python 3 with
  [cypari2](https://github.com/sagemath/cypari2).
- [`astra/`](astra/): Astra's package, unchanged. `Tetrahedral-checks.zip` is the original file
  and also holds the two lists of primes (`cubic163.csv`, `cubic61.csv`).

## License and credit

Apache License 2.0; see [LICENSE](LICENSE). You may use, change and share this freely. If you
redistribute it, or anything built from it, the license requires you to keep the attribution in
[NOTICE](NOTICE), which names Crispin Muessle.

## References

- S. Rubinstein-Salzedo, Invariants for A₄ fields and the Cohen–Lenstra heuristics,
  arXiv:1210.2773.
- N. Boston and M. R. Bush, arXiv:2012.14824, on 2-class towers of cyclic cubic fields (named by
  Astra; not read in full).
- H. Cohn, Quaternionic compositum genus, J. Number Theory 11 (1979), 399–411.
- F. Lemmermeyer, Unramified quaternion extensions of quadratic number fields, J. Théor. Nombres
  Bordeaux 9 (1997), 51–68; arXiv:1310.6606.
- The LMFDB, <https://www.lmfdb.org>: number fields 4.4.26569.1, 4.4.33489.1, 8.0.705911761.1,
  8.0.10093618089.1.
- Further references are in [`astra/README.md`](astra/README.md).

---

© 2026 Crispin Muessle. Licensed under the Apache License 2.0.
