import Mathlib

/-!
# The tetrahedral sign is well defined (conductor 163)

`f = t⁴ − t³ − 7t² + 2t + 9`. For two distinct roots `a`, `b` of `f` in any field, the product
`(a + 2)(b + 2)` is a nonzero square, by an explicit polynomial identity. Hence, modulo a prime
`p`, `−(a + 2)` is a square exactly when `−(b + 2)` is: the Legendre symbol that defines the sign
of `p` does not depend on the root.

This file proves only that. It does not prove the rule that reads the sign off a norm; see
`note/proof.md` for the proof of the rule on paper.

The certificate `H`, `P` was found by GPT-6.3 Astra (OpenAI); the Lean proof was written by
Claude (Anthropic).
-/

namespace TetrahedralSign

/-- The quartic of conductor 163. -/
def f {R : Type*} [CommRing R] (t : R) : R := t ^ 4 - t ^ 3 - 7 * t ^ 2 + 2 * t + 9

/-- `H a b / (a - b)` is a square root of `(a + 2)(b + 2)` when `a ≠ b` are roots of `f`. -/
def H {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 2 + b ^ 2 + a * b * (a + b) - 3 * (a + b) - 7

/-- The cofactor in the identity `H_identity`. -/
def P {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 3 + a ^ 2 * b + a ^ 2 + 2 * a * b - 6 * a + b - 7

/-- The polynomial identity behind everything else in this file. -/
theorem H_identity {R : Type*} [CommRing R] (a b : R) :
    (a - b) * (H a b ^ 2 - (a - b) ^ 2 * ((a + 2) * (b + 2))) = P b a * f a - P a b * f b := by
  simp only [H, P, f]; ring

theorem f_neg_two {R : Type*} [CommRing R] : f (-2 : R) = 1 := by
  simp only [f]; ring

/-- A root of `f` in a field is not `-2`. -/
theorem add_two_ne_zero {F : Type*} [Field F] (a : F) (ha : f a = 0) : a + 2 ≠ 0 := by
  intro h
  have h2 : a = -2 := by linear_combination h
  rw [h2, f_neg_two] at ha
  exact one_ne_zero ha

/-- For two distinct roots of `f` in a field, `(a + 2)(b + 2)` is an explicit square. -/
theorem mul_eq_sq {F : Type*} [Field F] (a b : F) (ha : f a = 0) (hb : f b = 0) (hab : a ≠ b) :
    (a + 2) * (b + 2) = (H a b / (a - b)) ^ 2 := by
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h := H_identity a b
  rw [ha, hb, mul_zero, mul_zero, sub_zero] at h
  have h2 : H a b ^ 2 = (a - b) ^ 2 * ((a + 2) * (b + 2)) :=
    sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  rw [div_pow, h2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hd)]

/-- For two distinct roots `a`, `b` of `f` in a field, `−(a + 2)` is a square exactly when
`−(b + 2)` is. -/
theorem isSquare_neg_add_two_iff {F : Type*} [Field F] (a b : F)
    (ha : f a = 0) (hb : f b = 0) (hab : a ≠ b) :
    IsSquare (-(a + 2)) ↔ IsSquare (-(b + 2)) := by
  have ha2 : -(a + 2) ≠ 0 := neg_ne_zero.mpr (add_two_ne_zero a ha)
  have hb2 : -(b + 2) ≠ 0 := neg_ne_zero.mpr (add_two_ne_zero b hb)
  have key : -(a + 2) * -(b + 2) = H a b / (a - b) * (H a b / (a - b)) := by
    rw [neg_mul_neg, mul_eq_sq a b ha hb hab, sq]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨H a b / (a - b) / x, ?_⟩
    have h1 : H a b / (a - b) / x * (H a b / (a - b) / x)
        = H a b / (a - b) * (H a b / (a - b)) / (x * x) := by ring
    rw [h1, ← key, ← hx, mul_div_cancel_left₀ _ ha2]
  · rintro ⟨y, hy⟩
    refine ⟨H a b / (a - b) / y, ?_⟩
    have h1 : H a b / (a - b) / y * (H a b / (a - b) / y)
        = H a b / (a - b) * (H a b / (a - b)) / (y * y) := by ring
    rw [h1, ← key, ← hy, mul_div_cancel_right₀ _ hb2]

/-- **The sign does not depend on the root.** For a prime `p` and two distinct roots `a`, `b` of
`f` modulo `p`, `−(a + 2)` is a square modulo `p` exactly when `−(b + 2)` is. -/
theorem sign_well_defined (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (ha : f a = 0) (hb : f b = 0) (hab : a ≠ b) :
    IsSquare (-(a + 2)) ↔ IsSquare (-(b + 2)) :=
  isSquare_neg_add_two_iff a b ha hb hab

end TetrahedralSign

#print axioms TetrahedralSign.sign_well_defined
