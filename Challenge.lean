module

public import Mathlib

/-!
# The tetrahedral sign for conductor 163 — statements

This file states the results that are proved in `Solution.lean`.  It contains four definitions
and four statements, each with `sorry`.  Comparator checks that `Solution.lean` proves exactly
these statements.

## Background

Let K₃ be the cyclic cubic field of conductor 163.  Its 2-class group is (2,2), its Hilbert
2-class field M has Galois group A₄ over ℚ, and above M there is a quadratic extension L,
unramified at all finite primes, with Gal(L/ℚ) = SL(2,3), the binary tetrahedral group (the
group of the 24-cell).  A prime p that splits completely in M has a Frobenius in
Gal(L/M) = {±1}, called here the *sign* of p.

M contains the quartic field K₄ = ℚ(t), where t is a root of f = t⁴ − t³ − 7t² + 2t + 9, and
L = M(√w) with w = t² − 8.  The primes that split completely in M are the primes p ≠ 163 modulo
which f has four roots, and the sign of p is +1 exactly when β² − 8 is a square mod p, for a
root β of f mod p.

Rule 1 says: write p or −p as a norm from ℤ[t]; the sign is +1 exactly when it is +p that is a
norm.  Below, u = t + 2, a root of g = u⁴ − 9u³ + 23u² − 14u + 1, and ℤ[t] = ℤ[u] = ℤ[X]/(g).

## What is stated

1. `sign_well_defined`: for two distinct roots a, b of f modulo a prime p, −(a + 2) is a square
   mod p exactly when −(b + 2) is.
2. `w_square_iff`: for a root t of f in any commutative ring, t² − 8 is a square exactly when
   −(t + 2) is.  So results 1 and 3 can be read with either radicand.
3. `rule1_linear`: rule 1 for the primes p = ±G x y, where G x y is the norm of x + y u.  This is
   a thin family, kept because its proof is short and independent of result 4.
4. `rule1_norm`: rule 1 in general.  Let p be an odd prime modulo which f has four roots, given
   by their elementary symmetric functions, and let p = s · N(a + b u + c u² + d u³) with
   s = ±1, N the norm of ℤ[X]/(g) over ℤ.  Then for every root β of f mod p, β² − 8 is a square
   mod p exactly when s = 1.

## What is not stated

* That the square class of β² − 8 mod p is the Frobenius sign of p in L.  This is the reading
  of the results; it rests on class field theory and computed facts about the fields (see
  `note/proof.md`) and is not formalized.  It needs four distinct roots, that is p ≠ 163; the
  hypotheses of result 4 allow repeated roots, so result 4 also holds for p = 163.
* That every prime modulo which f has four roots is ± a norm (K₄ has class number 1).  Result 4
  takes the representation as a hypothesis.  Given result 4, at most one of p, −p is a norm.
* That ℤ[X]/(g) is the ring ℤ[t] inside the field K₄ (g is irreducible), and that it is the
  full ring of integers.  The norm in result 4 is the norm of the ring ℤ[X]/(g).
* Rule 2 (a second field, where the sign is a congruence condition) and the general statement
  for other cubic fields.  They are tested by computer and argued on paper in the repository.

The statements follow from class field theory; the Lean proofs are elementary (integer
determinants, the Chinese remainder theorem, quadratic reciprocity for Jacobi symbols, and a
four-square identity).  The rule was not found in print, the literature search was not
exhaustive, and no claim of novelty is made.

Author: Crispin Muessle.  The proof strategy and part of the Lean are by GPT-6.3 Astra (OpenAI),
the rest of the Lean is by Claude (Anthropic); see `formalization.yaml` and the README.
-/

@[expose] public section

namespace Tetrahedral

open Polynomial in
/-- The quartic of `u = t + 2`, over `ℤ`. -/
noncomputable def gZ : ℤ[X] := X^4 - 9*X^3 + 23*X^2 - 14*X + 1

/-- The class of `X` in `ℤ[X]/(g)`. -/
noncomputable def uZ : AdjoinRoot gZ := AdjoinRoot.root gZ

end Tetrahedral

namespace TetrahedralSign

/-- The quartic of conductor 163. -/
def f {R : Type*} [CommRing R] (t : R) : R := t ^ 4 - t ^ 3 - 7 * t ^ 2 + 2 * t + 9

/-- The norm form of `x + y (t + 2)`. -/
def G {R : Type*} [CommRing R] (x y : R) : R :=
  x ^ 4 + 9 * x ^ 3 * y + 23 * x ^ 2 * y ^ 2 + 14 * x * y ^ 3 + y ^ 4

/-- **Result 1.**  For a prime `p` and two distinct roots `a`, `b` of `f` modulo `p`, `−(a + 2)`
is a square modulo `p` exactly when `−(b + 2)` is. -/
theorem sign_well_defined (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (ha : f a = 0) (hb : f b = 0) (hab : a ≠ b) :
    IsSquare (-(a + 2)) ↔ IsSquare (-(b + 2)) := by
  sorry

/-- **Result 2.**  For a root `t` of `f` in any commutative ring, `t² − 8` is a square exactly
when `−(t + 2)` is. -/
theorem w_square_iff {R : Type*} [CommRing R] (t : R) (ht : f t = 0) :
    IsSquare (t^2 - 8) ↔ IsSquare (-(t + 2)) := by
  sorry

/-- **Result 3.**  Let the odd prime `p` be `s · G x y` with `s = ±1` and `x`, `y` coprime and
nonzero.  Then for every root `b` of `f` modulo `p`, `−(b + 2)` is a square modulo `p` exactly
when `s = 1`. -/
theorem rule1_linear (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : IsCoprime x y) (s : ℤ) (hs : s = 1 ∨ s = -1) (hG : (p : ℤ) = s * G x y)
    (b : ZMod p) (hb : f b = 0) : IsSquare (-(b + 2)) ↔ s = 1 := by
  sorry

/-- **Result 4, rule 1.**  Let `p` be an odd prime modulo which `f` has four roots `t1 … t4`
(with multiplicity; given by their elementary symmetric functions), and let
`p = s · N(a + b u + c u² + d u³)` with `s = ±1`, where `N` is the norm of `ℤ[X]/(g)` over `ℤ`
and `u` is the class of `X`.  Then for every root `β` of `f` modulo `p`, `β² − 8` is a square
modulo `p` exactly when `s = 1`. -/
theorem rule1_norm (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (t1 t2 t3 t4 : ZMod p)
    (h1 : t1 + t2 + t3 + t4 = 1)
    (h2 : t1*t2 + t1*t3 + t1*t4 + t2*t3 + t2*t4 + t3*t4 = -7)
    (h3 : t1*t2*t3 + t1*t2*t4 + t1*t3*t4 + t2*t3*t4 = -2)
    (h4 : t1*t2*t3*t4 = 9)
    (a b c d s : ℤ) (hs : s = 1 ∨ s = -1)
    (hN : (p:ℤ) = s * Algebra.norm ℤ ((a : AdjoinRoot Tetrahedral.gZ) + b * Tetrahedral.uZ
      + c * Tetrahedral.uZ^2 + d * Tetrahedral.uZ^3))
    (β : ZMod p) (hβ : f β = 0) : IsSquare (β^2 - 8) ↔ s = 1 := by
  sorry

end TetrahedralSign
