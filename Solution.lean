module

public import Mathlib

/-!
# The tetrahedral sign for conductor 163: proofs

This file is the proof (the Solution) for the statements in `Challenge.lean`. Build with
`lake build`; the Lean and Mathlib versions are pinned in the project files.

`f = t⁴ − t³ − 7t² + 2t + 9`, and `u = t + 2`, a root of `g = u⁴ − 9u³ + 23u² − 14u + 1`.

1. `TetrahedralSign.sign_well_defined`. For two distinct roots `a`, `b` of `f` in any field,
   `(a + 2)(b + 2)` is a nonzero square, by an explicit polynomial identity. Hence, modulo a
   prime `p`, `−(a + 2)` is a square exactly when `−(b + 2)` is: the Legendre symbol that
   defines the sign of `p` does not depend on the root.

2. `TetrahedralSign.rule1_linear`. Rule 1 for the primes `p = ±G x y`, where
   `G x y = x⁴ + 9x³y + 23x²y² + 14xy³ + y⁴` is the norm of `x + y u`.

3. `TetrahedralSign.rule1`. Rule 1 in general. Let `p` be an odd prime modulo which `f` has four
   roots (given by their elementary symmetric functions), and let `p = s · normU a b c d` with
   `s = ±1`, where `normU a b c d` is the norm of `a + b u + c u² + d u³`, written as the
   determinant of the Hankel form `(x, y) ↦ λ(π x y)`. Then for every root `β` of `f` modulo `p`,
   `−(β + 2)` is a square exactly when `s = 1`.

4. `Tetrahedral.normU_Z`, `Tetrahedral.normU_Q`: `normU a b c d` is the algebra norm of
   `a + b u + c u² + d u³` in `ℤ[X]/(g)` and in `ℚ[X]/(g)`. `TetrahedralSign.w_square_iff`: for a
   root `t` of `f` in any commutative ring, `t² − 8` is a square exactly when `−(t + 2)` is.
   `TetrahedralSign.rule1_norm` is rule 1 stated with the algebra norm and with `β² − 8`.

The hypotheses of part 3 allow repeated roots, so `rule1` also covers the ramified prime 163
(`normU 23 (−38) 10 0 = −163`). Reading the square class as a Frobenius needs four distinct
roots, that is p ≠ 163; that reading is not formalized.

How part 3 is proved. The two integral forms of `π` and of `−uπ` have the same determinant `±p`.
`start` gives them bases in which their leading minors are odd and agree modulo 4; `prepare`
makes consecutive minors coprime by shears chosen with the Chinese remainder theorem;
`three_rel` relates the third minors modulo `p`; `inertia` shows the two signatures are
complementary, using the four-square identity `(u² − 1)² + (5u)² = u (9u² + 14)` over `ℚ`
instead of real embeddings; `Gram.sign_of_certificate` turns this into the value of a Jacobi
symbol by repeated quadratic reciprocity.

Credit. The certificate `H`, `P` in part 1, the strategy of the proof of part 3, and the Lean
text of the sections `Tetrahedral.Minors`, `Tetrahedral.Jacobi` and the first `Tetrahedral.Gram`
section (ending with `sign_of_certificate`) are by GPT-6.3 Astra (OpenAI); that Lean text was
transcribed here from Astra's output. Part 4 except `rule1_w` and `rule1_norm` is also by Astra,
from its review of `rule1`. All other Lean in this file was written by Claude
(Anthropic). The work was directed by Crispin Muessle.
-/

@[expose] public section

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

/-!
## Rule 1 for primes with a linear norm element

With `u = t + 2`, the norm of `x + y u` is `G x y = x⁴ + 9x³y + 23x²y² + 14xy³ + y⁴`.
For coprime nonzero integers `x`, `y` and an odd `n = ±G x y`, the Jacobi symbol of `x * y`
modulo `n` is that sign (`jacobi_linear`). So for a prime `p = ±G x y`, and any root `b` of the
quartic modulo `p`, `-(b + 2)` is a square exactly when the sign is `+` (`rule1_linear`).
The proof uses quadratic reciprocity for Jacobi symbols and a finite check modulo 8.
-/

/-- The norm form of `x + y (t + 2)`. -/
def G {R : Type*} [CommRing R] (x y : R) : R :=
  x ^ 4 + 9 * x ^ 3 * y + 23 * x ^ 2 * y ^ 2 + 14 * x * y ^ 3 + y ^ 4

/-- The character mod 4, as a function on `ZMod 8`. -/
def c4 (v : ZMod 8) : ℤ := if v = 1 ∨ v = 5 then 1 else if v = 3 ∨ v = 7 then -1 else 0

/-- The character `(2/·)`, as a function on `ZMod 8`. -/
def c8 (v : ZMod 8) : ℤ := if v = 1 ∨ v = 7 then 1 else if v = 3 ∨ v = 5 then -1 else 0

/-- "Congruent to 3 mod 4", on `ZMod 8`. -/
def q3 (v : ZMod 8) : Prop := v = 3 ∨ v = 7

instance : DecidablePred q3 := fun v => inferInstanceAs (Decidable (v = 3 ∨ v = 7))

/-- `c` if `σ = -1`, else `1`. -/
def tw (σ c : ℤ) : ℤ := if σ = -1 then c else 1

def sgZ (b : Bool) : ℤ := if b then -1 else 1

def sg8 (b : Bool) : ZMod 8 := if b then -1 else 1

/-- The residue of `n = ±G x y` modulo 8, from the data of `x` and `y`. -/
def NN (Mx My Ex Ey : ZMod 8) (bx by_ bs : Bool) : ZMod 8 :=
  sg8 bs * G (sg8 bx * (Ex * Mx)) (sg8 by_ * (Ey * My))

theorem cast_sg (b : Bool) : ((sgZ b : ℤ) : ZMod 8) = sg8 b := by
  cases b <;> simp [sgZ, sg8]

theorem sg_exists (σ : ℤ) (h : σ = 1 ∨ σ = -1) : ∃ b : Bool, σ = sgZ b := by
  rcases h with rfl | rfl
  · exact ⟨false, by simp [sgZ]⟩
  · exact ⟨true, by simp [sgZ]⟩

theorem chi4_nat (n : ℕ) : ZMod.χ₄ (n : ZMod 4) = c4 (n : ZMod 8) := by
  rw [ZMod.χ₄_nat_eq_if_mod_four, ← ZMod.natCast_mod n 8]
  have h2 : n % 2 = n % 8 % 2 := by omega
  have h4 : n % 4 = n % 8 % 4 := by omega
  rw [h2, h4]
  have h : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize n % 8 = r at h ⊢
  interval_cases r <;> decide

theorem chi8_nat (n : ℕ) : ZMod.χ₈ (n : ZMod 8) = c8 (n : ZMod 8) :=
  (by decide : ∀ v : ZMod 8, ZMod.χ₈ v = c8 v) _

theorem q3_nat (n : ℕ) : n % 4 = 3 ↔ q3 (n : ZMod 8) := by
  rw [← ZMod.natCast_mod n 8]
  have h4 : n % 4 = n % 8 % 4 := by omega
  rw [h4]
  have h : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize n % 8 = r at h ⊢
  interval_cases r <;> decide

theorem odd_nat (n : ℕ) (hn : n % 2 = 1) : c4 (n : ZMod 8) ≠ 0 := by
  rw [← ZMod.natCast_mod n 8]
  have h2 : n % 8 % 2 = 1 := by omega
  have h : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize n % 8 = r at h h2 ⊢
  interval_cases r <;> first | decide | omega

theorem two_pow_cases (e : ℕ) :
    (2 : ZMod 8) ^ e = 1 ∨ (2 : ZMod 8) ^ e = 2 ∨ (2 : ZMod 8) ^ e = 4 ∨ (2 : ZMod 8) ^ e = 0 := by
  obtain h | h | h | h : e = 0 ∨ e = 1 ∨ e = 2 ∨ 3 ≤ e := by omega
  · subst h; left; decide
  · subst h; right; left; decide
  · subst h; right; right; left; decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    right; right; right
    have h3 : (2 : ZMod 8) ^ 3 = 0 := by decide
    rw [pow_add, h3, zero_mul]

theorem pow_bridge (e : ℕ) (c : ℤ) (hc : c = 1 ∨ c = -1) (h0 : (2 : ZMod 8) ^ e = 0 → c = 1) :
    c ^ e = if (2 : ZMod 8) ^ e = 2 then c else 1 := by
  obtain h | h | h | h : e = 0 ∨ e = 1 ∨ e = 2 ∨ 3 ≤ e := by omega
  · subst h
    rw [pow_zero, pow_zero]
    split_ifs with h2
    · exact absurd h2 (by decide)
    · rfl
  · subst h
    rw [pow_one, pow_one]
    split_ifs with h2
    · rfl
    · exact absurd rfl h2
  · subst h
    split_ifs with h2
    · exact absurd h2 (by decide)
    · rcases hc with rfl | rfl <;> norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h3 : (2 : ZMod 8) ^ 3 = 0 := by decide
    have h8 : (2 : ZMod 8) ^ (3 + k) = 0 := by rw [pow_add, h3, zero_mul]
    rw [h0 h8, one_pow, h8]
    split_ifs with h2
    · exact absurd h2 (by decide)
    · rfl

/-- Reciprocity for an odd positive numerator `m` when `b ≡ s w²` modulo `m`. -/
theorem jac_odd (m b : ℕ) (hm : m % 2 = 1) (hb : b % 2 = 1) (s w : ℤ) (hs : s = 1 ∨ s = -1)
    (hw : w.gcd m = 1) (h : (b : ℤ) % m = (s * w ^ 2) % m) :
    jacobiSym m b =
      (if q3 (m : ZMod 8) ∧ q3 (b : ZMod 8) then -1 else 1) * tw s (c4 (m : ZMod 8)) := by
  have hbm : jacobiSym (b : ℤ) m = tw s (c4 (m : ZMod 8)) := by
    rw [jacobiSym.mod_left' h, jacobiSym.mul_left, jacobiSym.sq_one' hw, mul_one]
    rcases hs with rfl | rfl
    · rw [jacobiSym.one_left]; simp [tw]
    · rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr hm), chi4_nat]; simp [tw]
  rw [← jacobiSym.quadratic_reciprocity_if hm hb, hbm]
  simp only [q3_nat]
  split_ifs <;> ring

/-- The Jacobi symbol of a nonzero integer `a` modulo an odd `b` with `b ≡ s z⁴` modulo `a`. -/
theorem jac_int (a : ℤ) (ha : a ≠ 0) (b : ℕ) (hb : b % 2 = 1) (s z : ℤ) (hs : s = 1 ∨ s = -1)
    (hz : IsCoprime z a) (h : a ∣ (b : ℤ) - s * z ^ 4) :
    ∃ (e m : ℕ) (σ : ℤ), m % 2 = 1 ∧ (σ = 1 ∨ σ = -1) ∧ a = σ * (2 ^ e * m) ∧
      jacobiSym a b = tw σ (c4 (b : ZMod 8)) * c8 (b : ZMod 8) ^ e *
        ((if q3 (m : ZMod 8) ∧ q3 (b : ZMod 8) then -1 else 1) * tw s (c4 (m : ZMod 8))) := by
  obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr ha)
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
  have hbo : Odd b := Nat.odd_iff.mpr hb
  have habs : (a.natAbs : ℤ) = 2 ^ e * m := by rw [he]; push_cast; ring
  have hmdvd : (m : ℤ) ∣ a := by
    have h1 : (m : ℤ) ∣ (a.natAbs : ℤ) := by rw [habs]; exact dvd_mul_left _ _
    exact Int.dvd_natAbs.mp h1
  have hw : (z ^ 2).gcd m = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ((hz.of_isCoprime_of_dvd_right hmdvd).pow_left)
  have hmod : (b : ℤ) % m = (s * (z ^ 2) ^ 2) % m := by
    have h2 : (m : ℤ) ∣ (b : ℤ) - s * (z ^ 2) ^ 2 := by
      have e2 : (z ^ 2) ^ 2 = z ^ 4 := by ring
      rw [e2]; exact hmdvd.trans h
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h2)
  have core := jac_odd m b hm2 hb s (z ^ 2) hs hw hmod
  have h2pow : jacobiSym ((2 : ℤ) ^ e * m) b = c8 (b : ZMod 8) ^ e *
      ((if q3 (m : ZMod 8) ∧ q3 (b : ZMod 8) then -1 else 1) * tw s (c4 (m : ZMod 8))) := by
    rw [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two hbo, chi8_nat, core]
  rcases Int.natAbs_eq a with h1 | h1
  · rw [habs] at h1
    refine ⟨e, m, 1, hm2, Or.inl rfl, by rw [one_mul]; exact h1, ?_⟩
    rw [h1, h2pow]; simp [tw]
  · rw [habs] at h1
    refine ⟨e, m, -1, hm2, Or.inr rfl, by rw [h1]; ring, ?_⟩
    rw [h1, jacobiSym.neg _ hbo, chi4_nat, h2pow]; simp [tw]; ring_nf

/-- The finite check modulo 8. -/
theorem FIN : ∀ Mx : ZMod 8, c4 Mx ≠ 0 → ∀ My : ZMod 8, c4 My ≠ 0 →
    ∀ Ex : ZMod 8, (Ex = 1 ∨ Ex = 2 ∨ Ex = 4 ∨ Ex = 0) →
    ∀ Ey : ZMod 8, (Ey = 1 ∨ Ey = 2 ∨ Ey = 4 ∨ Ey = 0) →
    ∀ bx by_ bs : Bool, c4 (NN Mx My Ex Ey bx by_ bs) ≠ 0 → (bs = true → bx ≠ by_) →
      (c8 (NN Mx My Ex Ey bx by_ bs) = 1 ∨ c8 (NN Mx My Ex Ey bx by_ bs) = -1) ∧
      (Ex = 0 → c8 (NN Mx My Ex Ey bx by_ bs) = 1) ∧
      (Ey = 0 → c8 (NN Mx My Ex Ey bx by_ bs) = 1) ∧
      (tw (sgZ bx) (c4 (NN Mx My Ex Ey bx by_ bs)) *
          (if Ex = 2 then c8 (NN Mx My Ex Ey bx by_ bs) else 1) *
          ((if q3 Mx ∧ q3 (NN Mx My Ex Ey bx by_ bs) then -1 else 1) * tw (sgZ bs) (c4 Mx))) *
        (tw (sgZ by_) (c4 (NN Mx My Ex Ey bx by_ bs)) *
          (if Ey = 2 then c8 (NN Mx My Ex Ey bx by_ bs) else 1) *
          ((if q3 My ∧ q3 (NN Mx My Ex Ey bx by_ bs) then -1 else 1) * tw (sgZ bs) (c4 My))) =
        sgZ bs := by
  decide

theorem G_pos (x y : ℤ) (h : 0 < x * y) : 0 < G x y := by
  have e : G x y = x ^ 4 + y ^ 4 + (x * y) * (9 * x ^ 2 + 14 * y ^ 2) + 23 * (x * y) ^ 2 := by
    simp only [G]; ring
  rw [e]
  have h1 : 0 ≤ x ^ 4 := by positivity
  have h2 : 0 ≤ y ^ 4 := by positivity
  have h3 : 0 ≤ (x * y) * (9 * x ^ 2 + 14 * y ^ 2) := mul_nonneg h.le (by positivity)
  have h4 : 0 < (x * y) ^ 2 := pow_pos h 2
  linarith

/-- **Linear reciprocity.** For coprime nonzero integers `x`, `y` and an odd `n = s · G x y`
with `s = ±1`, the Jacobi symbol of `x * y` modulo `n` is `s`. -/
theorem jacobi_linear (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : IsCoprime x y) (n : ℕ)
    (hn2 : n % 2 = 1) (s : ℤ) (hs : s = 1 ∨ s = -1) (hn : (n : ℤ) = s * G x y) :
    jacobiSym (x * y) n = s := by
  have hdx : x ∣ (n : ℤ) - s * y ^ 4 :=
    ⟨s * (x ^ 3 + 9 * x ^ 2 * y + 23 * x * y ^ 2 + 14 * y ^ 3), by rw [hn]; simp only [G]; ring⟩
  have hdy : y ∣ (n : ℤ) - s * x ^ 4 :=
    ⟨s * (9 * x ^ 3 + 23 * x ^ 2 * y + 14 * x * y ^ 2 + y ^ 3), by rw [hn]; simp only [G]; ring⟩
  obtain ⟨ex, mx, σx, hmx, hσx, hxe, hJx⟩ := jac_int x hx n hn2 s y hs hxy.symm hdx
  obtain ⟨ey, my, σy, hmy, hσy, hye, hJy⟩ := jac_int y hy n hn2 s x hs hxy hdy
  obtain ⟨bx, rfl⟩ := sg_exists σx hσx
  obtain ⟨by_, rfl⟩ := sg_exists σy hσy
  obtain ⟨bs, rfl⟩ := sg_exists s hs
  have hN : (n : ZMod 8) = NN (mx : ZMod 8) (my : ZMod 8) ((2 : ZMod 8) ^ ex) ((2 : ZMod 8) ^ ey)
      bx by_ bs := by
    have h1 : ((n : ℤ) : ZMod 8) = ((sgZ bs * G (sgZ bx * (2 ^ ex * (mx : ℤ)))
        (sgZ by_ * (2 ^ ey * (my : ℤ))) : ℤ) : ZMod 8) := by rw [hn, ← hxe, ← hye]
    simpa [G, NN, cast_sg] using h1
  have hsign : bs = true → bx ≠ by_ := by
    intro hbs hbb
    have hσ : sgZ bx * sgZ by_ = 1 := by rw [hbb]; cases by_ <;> simp [sgZ]
    have hpx : (0 : ℤ) < 2 ^ ex * mx :=
      mul_pos (by positivity) (by exact_mod_cast (by omega : 0 < mx))
    have hpy : (0 : ℤ) < 2 ^ ey * my :=
      mul_pos (by positivity) (by exact_mod_cast (by omega : 0 < my))
    have hxy0 : 0 < x * y := by
      have e1 : x * y = (sgZ bx * sgZ by_) * ((2 ^ ex * mx) * (2 ^ ey * my)) := by
        rw [hxe, hye]; ring
      rw [e1, hσ, one_mul]; exact mul_pos hpx hpy
    have hG := G_pos x y hxy0
    have hnpos : (0 : ℤ) ≤ n := by positivity
    rw [hn, hbs] at hnpos
    simp [sgZ] at hnpos
    linarith
  obtain ⟨hc, h0x, h0y, hfin⟩ := FIN (mx : ZMod 8) (odd_nat mx hmx) (my : ZMod 8) (odd_nat my hmy)
    ((2 : ZMod 8) ^ ex) (two_pow_cases ex) ((2 : ZMod 8) ^ ey) (two_pow_cases ey) bx by_ bs
    (by rw [← hN]; exact odd_nat n hn2) hsign
  rw [← hN] at hc h0x h0y hfin
  rw [jacobiSym.mul_left, hJx, hJy, pow_bridge ex _ hc h0x, pow_bridge ey _ hc h0y]
  exact hfin

theorem legendre_linear (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : IsCoprime x y) (s : ℤ) (hs : s = 1 ∨ s = -1) (hG : (p : ℤ) = s * G x y) :
    legendreSym p (x * y) = s := by
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp.out).resolve_left hp2
  rw [jacobiSym.legendreSym.to_jacobiSym]
  exact jacobi_linear x y hx hy hxy p hodd s hs hG

theorem xy_ne_zero (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : IsCoprime x y) (s : ℤ) (hs : s = 1 ∨ s = -1) (hG : (p : ℤ) = s * G x y) :
    (((x * y : ℤ)) : ZMod p) ≠ 0 := by
  intro h0
  have h1 := (legendreSym.eq_zero_iff p (x * y)).mpr h0
  rw [legendre_linear p hp2 x y hx hy hxy s hs hG] at h1
  rcases hs with rfl | rfl <;> norm_num at h1

/-- **Rule 1 for primes with a linear norm element.** If an odd prime `p` is `s · G x y` with
`s = ±1` and `x`, `y` coprime and nonzero, then `x * y` is a square modulo `p` exactly when
`s = 1`, that is, when `p` itself (and not `−p`) is the norm of `x + y (t + 2)`. -/
theorem rule_linear (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : IsCoprime x y) (s : ℤ) (hs : s = 1 ∨ s = -1) (hG : (p : ℤ) = s * G x y) :
    IsSquare (((x * y : ℤ)) : ZMod p) ↔ s = 1 := by
  rw [← legendreSym.eq_one_iff p (xy_ne_zero p hp2 x y hx hy hxy s hs hG),
    legendre_linear p hp2 x y hx hy hxy s hs hG]

/-- The residue `r` with `y (r + 2) + x = 0` is a root of the quartic modulo `p`. -/
theorem root_of_linear (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : IsCoprime x y) (s : ℤ) (hs : s = 1 ∨ s = -1) (hG : (p : ℤ) = s * G x y)
    (r : ZMod p) (hr : (y : ZMod p) * (r + 2) + (x : ZMod p) = 0) : f r = 0 := by
  have hne := xy_ne_zero p hp2 x y hx hy hxy s hs hG
  have hy0 : (y : ZMod p) ≠ 0 := by
    intro h; apply hne; rw [Int.cast_mul, h, mul_zero]
  have hxe : (x : ZMod p) = -((y : ZMod p) * (r + 2)) := by linear_combination hr
  have h0 : ((G x y : ℤ) : ZMod p) = 0 := by
    have h1 : ((p : ℤ) : ZMod p) = ((s * G x y : ℤ) : ZMod p) := by rw [hG]
    rw [Int.cast_natCast, ZMod.natCast_self, Int.cast_mul] at h1
    rcases hs with rfl | rfl
    · simpa using h1.symm
    · simpa using h1.symm
  have h2 : ((G x y : ℤ) : ZMod p) = (y : ZMod p) ^ 4 * f r := by
    simp only [G, f]; push_cast; rw [hxe]; ring
  rw [h2] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 4 hy0)

/-- **Rule 1, in terms of the root.** With `r` the root of the quartic modulo `p` attached to
the norm element `x + y (t + 2)`, `-(r + 2)` is a square modulo `p` exactly when `s = 1`. -/
theorem rule_linear_root (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : IsCoprime x y) (s : ℤ) (hs : s = 1 ∨ s = -1) (hG : (p : ℤ) = s * G x y)
    (r : ZMod p) (hr : (y : ZMod p) * (r + 2) + (x : ZMod p) = 0) :
    IsSquare (-(r + 2)) ↔ s = 1 := by
  rw [← rule_linear p hp2 x y hx hy hxy s hs hG]
  have hne := xy_ne_zero p hp2 x y hx hy hxy s hs hG
  have hy0 : (y : ZMod p) ≠ 0 := by
    intro h; apply hne; rw [Int.cast_mul, h, mul_zero]
  have hxe : (x : ZMod p) = -((y : ZMod p) * (r + 2)) := by linear_combination hr
  have e : (((x * y : ℤ)) : ZMod p) = (-(r + 2)) * ((y : ZMod p) * y) := by
    rw [Int.cast_mul, hxe]; ring
  rw [e]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c * y, by rw [hc]; ring⟩
  · rintro ⟨c, hc⟩
    refine ⟨c / y, ?_⟩
    rw [div_mul_div_comm, ← hc]
    exact (mul_div_cancel_right₀ _ (mul_ne_zero hy0 hy0)).symm

/-- **Rule 1 for primes with a linear norm element, for every root.** Let the odd prime `p`
be `s · G x y` with `s = ±1` and `x`, `y` coprime and nonzero. Then for every root `b` of the
quartic modulo `p`, `-(b + 2)` is a square modulo `p` exactly when `s = 1`. -/
theorem rule1_linear (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : IsCoprime x y) (s : ℤ) (hs : s = 1 ∨ s = -1) (hG : (p : ℤ) = s * G x y)
    (b : ZMod p) (hb : f b = 0) : IsSquare (-(b + 2)) ↔ s = 1 := by
  have hne := xy_ne_zero p hp2 x y hx hy hxy s hs hG
  have hy0 : (y : ZMod p) ≠ 0 := by
    intro h; apply hne; rw [Int.cast_mul, h, mul_zero]
  obtain ⟨r, hr⟩ : ∃ r : ZMod p, (y : ZMod p) * (r + 2) + (x : ZMod p) = 0 :=
    ⟨-(x : ZMod p) / y - 2, by
      rw [sub_add_cancel, ← mul_div_assoc, mul_div_cancel_left₀ _ hy0]; ring⟩
  have hroot := rule_linear_root p hp2 x y hx hy hxy s hs hG r hr
  by_cases hbr : r = b
  · rw [← hbr]; exact hroot
  · rw [← sign_well_defined p r b (root_of_linear p hp2 x y hx hy hxy s hs hG r hr) hb hbr]
    exact hroot

/-- Two instances: `599 = G (-11) 2` (sign `+`) and `-919 = G (-2) 5` (sign `−`). -/
example : G (-11 : ℤ) 2 = 599 := by norm_num [G]

example : G (-2 : ℤ) 5 = -919 := by norm_num [G]

end TetrahedralSign

/-!
# Part 3: rule 1 for a general norm element

## Scalar identities, the Jacobi chain and the certificate theorem (GPT-6.3 Astra)
-/


/-! Scalar identities for the quartic sign argument. All variables are integers.
These expansions use the ring tactic. This file can also be
imported into a Mathlib project. Indices of the moment sequence start at zero.
-/
namespace Tetrahedral.Minors
set_option maxHeartbeats 4000000

def g (u : Int) := u^4 - 9*u^3 + 23*u^2 - 14*u + 1

def m (u : Int) := u^3 - 5*u^2 + 8*u - 3

theorem dyadic (u : Int) :
    (m u)^2 + u = (u^2-u+9)*g u + 16*(2*u^3-8*u^2+5*u) := by
  unfold m g
  ring

theorem positiveMultiplier (u : Int) :
    (u^2-1)^2 + (5*u)^2 - u*((3*u)^2+3^2+2^2+1^2) = g u := by
  unfold g
  ring

theorem fourSquares (a b c d x y z w : Int) :
    (a*x-b*y-c*z-d*w)^2 + (b*x+a*y-d*z+c*w)^2 +
    (c*x+d*y+a*z-b*w)^2 + (d*x-c*y+b*z+a*w)^2 =
    (a^2+b^2+c^2+d^2)*(x^2+y^2+z^2+w^2) := by
  ring

def d2 (a b e : Int) := a*e-b^2

-- Entries are read across the upper triangle of a symmetric matrix.
def d3 (a b c e f h : Int) := a*(e*h-f*f)-b*(b*h-c*f)+c*(b*f-c*e)

-- Rows 1,2,3 and columns 1,2,4 in the symmetric 4 by 4 matrix.
def off3 (a b c d e f k i : Int) := a*(e*i-k*f)-b*(b*i-k*c)+d*(b*f-e*c)

def d4 (a b c d e f k h i j : Int) :=
  a*d3 e f k h i j
  - b*(b*(h*j-i*i)-f*(c*j-i*d)+k*(c*i-h*d))
  + c*(b*(f*j-i*k)-e*(c*j-i*d)+k*(c*k-f*d))
  - d*(b*(f*i-h*k)-e*(c*i-h*d)+f*(c*k-f*d))

theorem border1 (a b e : Int) :
    1 * d2 a b e = a*e-b^2 := by
  unfold d2
  ring

theorem border2 (a b c e f h : Int) :
    a*d3 a b c e f h = d2 a b e * d2 a c h - (a*f-b*c)^2 := by
  unfold d2 d3
  ring

theorem border3 (a b c d e f k h i j : Int) :
    d2 a b e * d4 a b c d e f k h i j =
      d3 a b c e f h * d3 a b d e k j - (off3 a b c d e f k i)^2 := by
  unfold d2 d4 d3 off3
  ring

-- lambda extracts the u^3 coefficient. These are lambda(pi*u^j) for j=0..7.
def moments (a b c d : Int) : List Int :=
  [d, c+9*d, b+9*c+58*d, a+9*b+58*c+329*d,
   9*a+58*b+329*c+1752*d, 58*a+329*b+1752*c+9004*d,
   329*a+1752*b+9004*c+45288*d, 1752*a+9004*b+45288*c+224699*d]

def hankel (a b c d e f h : Int) := d4 a b c d c d e e f h

-- Shift from pi to -u*pi. Two consecutive Hankel determinants agree.
theorem shift (a b c d e f h i : Int)
    (he : e = 9*d-23*c+14*b-a) (hf : f = 9*e-23*d+14*c-b)
    (hh : h = 9*f-23*e+14*d-c) (hi : i = 9*h-23*f+14*e-d) :
    hankel (-b) (-c) (-d) (-e) (-f) (-h) (-i) = hankel a b c d e f h := by
  subst i h f e
  unfold hankel d4 d3
  ring

theorem linearNorm (x y : Int) :
    hankel 0 0 y (x+9*y) (9*x+58*y) (58*x+329*y) (329*x+1752*y) =
      x^4 + 9*x^3*y + 23*x^2*y^2 + 14*x*y^3 + y^4 := by
  unfold hankel d4 d3
  ring

end Tetrahedral.Minors

namespace Tetrahedral.Minors

-- All are identities before passage to the quotient by g.
theorem invertDen (x : ℤ) :
    (9*x^2+14)*(9*x^2-81*x+193) - 81*g x = 2621 := by
  unfold g
  ring

theorem invertU (x : ℤ) : x*(-x^3+9*x^2-23*x+14) = 1-g x := by
  unfold g
  ring

theorem frob8 (x : ℤ) :
    x^8-x = (x^4+9*x^3+58*x^2+329*x+1752)*g x
      + 2*(4502*x^3-17874*x^2+12099*x-876) := by
  unfold g
  ring

-- Test values 0,1,-1 determine a quadratic at an odd prime.
theorem polarPlus (a b c : ℤ) :
    (a+2*b+c)+(a-2*b+c)-2*a = 2*c := by ring
theorem polarMinus (a b c : ℤ) :
    (a+2*b+c)-(a-2*b+c) = 4*b := by ring
theorem polarPair (a b c d e f : ℤ) :
    (a+2*b+2*c+d+2*e+f)-(a+2*b+d)-(a+2*c+f)+a = 2*e := by ring

-- Adding twice another vector to a column and matching row
-- gives a change divisible by four in every affected principal minor.
theorem lift1 (a b c : ℤ) : a+4*b+4*c-a = 4*(b+c) := by ring

theorem lift2 (a b e v x y : ℤ) :
    d2 a (b+2*x) (e+4*v+4*y) - d2 a b e =
      4*(a*(v+y)-b*x-x^2) := by unfold d2; ring

theorem lift3 (a b c e f h v x y z : ℤ) :
    d3 a b (c+2*x) e (f+2*y) (h+4*v+4*z) - d3 a b c e f h =
    4*((a*e-b^2)*(v+z)-a*(f*y+y^2)-e*(c*x+x^2)+b*(c*y+f*x+2*x*y)) := by
  unfold d3
  ring

-- Basic completion of a square used in the rational elimination.
theorem complete (a b c x y : ℤ) :
    a*(a*x^2+2*b*x*y+c*y^2) = (a*x+b*y)^2 + d2 a b c*y^2 := by
  unfold d2
  ring

end Tetrahedral.Minors

namespace Tetrahedral.Minors
set_option maxHeartbeats 2000000
theorem det4 (a b c d e f k h i j : ℤ) :
    Matrix.det !![a,b,c,d; b,e,f,k; c,f,h,i; d,k,i,j] = d4 a b c d e f k h i j := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, d4, d3]
  ring
end Tetrahedral.Minors

/-! A signed Jacobi recurrence for four leading principal minors. -/
namespace Tetrahedral.Jacobi

set_option maxHeartbeats 2000000

def J (a b : ℤ) : ℤ := jacobiSym a b.natAbs

def residue (a b : ℤ) : ℤ := if a % 4 = 3 ∧ b % 4 = 1 then -1 else 1
def rise (a b : ℤ) : ℤ := if a < 0 ∧ 0 < b then -1 else 1

lemma normalize (a b : ℤ) (hb : b.natAbs % 2 = 1) :
    J a b = if a < 0 ∧ b.natAbs % 4 = 3 then
      -jacobiSym (a.natAbs : ℤ) b.natAbs else jacobiSym (a.natAbs : ℤ) b.natAbs := by
  unfold J
  by_cases ha : a < 0
  · have e : a = -(a.natAbs : ℤ) := by omega
    conv => lhs; rw [e, jacobiSym.neg _ (Nat.odd_iff.mpr hb)]
    rcases Nat.odd_mod_four_iff.mp hb with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h]; simp [h]
    · rw [ZMod.χ₄_nat_three_mod_four h]; simp [ha, h]
  · rw [Int.natAbs_of_nonneg (by omega : 0 ≤ a)]
    simp [ha]

theorem directed (a b : ℤ) (ha : a.natAbs % 2 = 1) (hb : b.natAbs % 2 = 1) :
    J a b = residue a b * rise a b * J (-b) a := by
  rw [normalize a b hb, normalize (-b) a ha, Int.natAbs_neg,
      ← jacobiSym.quadratic_reciprocity_if ha hb]
  unfold residue rise
  split_ifs <;> omega

-- The bordered-determinant identity is x*z = y*t - s^2.
theorem step (x y z t s : ℤ)
    (hy : y.natAbs % 2 = 1) (hz : z.natAbs % 2 = 1)
    (hxy : x.gcd y.natAbs = 1) (hs : s.gcd y.natAbs = 1)
    (hid : x*z = y*t - s^2) :
    J y z = residue y z * rise y z * J x y := by
  have hmod : x * (-z) ≡ s^2 [ZMOD (y.natAbs : ℤ)] := by
    rw [Int.modEq_iff_dvd, Int.natAbs_dvd]
    exact ⟨t, by rw [mul_neg, hid]; ring⟩
  have hh : J x y * J (-z) y = 1 := by
    unfold J
    rw [← jacobiSym.mul_left, jacobiSym.mod_left' hmod, jacobiSym.sq_one' hs]
  have he : J (-z) y = J x y := by
    have hsq : J x y ^ 2 = 1 := jacobiSym.sq_one hxy
    calc
      _ = (J x y ^ 2) * J (-z) y := by rw [hsq, one_mul]
      _ = J x y * (J x y * J (-z) y) := by ring
      _ = _ := by rw [hh, mul_one]
  rw [directed y z hy hz, he]

def R (a b c d : ℤ) := residue a b * residue b c * residue c d
def S (a b c d : ℤ) := rise a b * rise b c * rise c d

theorem chain (a b c d t u v x y z : ℤ)
    (ha : a.natAbs % 2 = 1) (hb : b.natAbs % 2 = 1)
    (hc : c.natAbs % 2 = 1) (hd : d.natAbs % 2 = 1)
    (hab : a.gcd b.natAbs = 1) (hbc : b.gcd c.natAbs = 1)
    (hx : x.gcd a.natAbs = 1) (hy : y.gcd b.natAbs = 1) (hz : z.gcd c.natAbs = 1)
    (h1 : b = a*t - x^2) (h2 : a*c = b*u - y^2) (h3 : b*d = c*v - z^2) :
    J c d = R a b c d * S a b c d := by
  rw [step b c d v z hc hd hbc hz h3, step a b c u y hb hc hab hy h2,
      step 1 a b t x ha hb (by simp) hx (by simpa using h1)]
  have h : J 1 a = 1 := jacobiSym.one_left _
  rw [h]
  unfold R S
  ring
end Tetrahedral.Jacobi

namespace Tetrahedral.Jacobi
set_option maxHeartbeats 2000000

def changes (a b c d : Bool) : Nat :=
  a.toNat + (a != b).toNat + (b != c).toNat + (c != d).toNat

def returns (a b c d : Bool) : ℤ :=
  (if a && !b then -1 else 1) * (if b && !c then -1 else 1) *
    (if c && !d then -1 else 1)

theorem paths : ∀ a b c d e f g : Bool,
    changes a b c d + changes e f g d = 4 →
    returns a b c d * returns e f g d = if d then (-1 : ℤ) else 1 := by
  decide

def negCount (a b c d : ℤ) :=
  changes (decide (a < 0)) (decide (b < 0)) (decide (c < 0)) (decide (d < 0))

lemma convertRise (a b : ℤ) (hb : b ≠ 0) :
    rise a b = if decide (a < 0) && !decide (b < 0) then -1 else 1 := by
  unfold rise
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  split_ifs <;> omega

lemma resSq (a b : ℤ) : residue a b ^ 2 = 1 := by
  unfold residue
  split <;> decide

/-- Feed in two chain results, matched residues, and complementary indices. -/
theorem compareChains (a b c e f g d : ℤ)
    (hb : b ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) (hd : d ≠ 0)
    (h1 : a % 4 = e % 4) (h2 : b % 4 = f % 4) (h3 : c % 4 = g % 4)
    (hi : negCount a b c d + negCount e f g d = 4)
    (hA : J c d = R a b c d * S a b c d)
    (hB : J g d = R e f g d * S e f g d) :
    J c d * J g d = if d < 0 then -1 else 1 := by
  have hr : R a b c d = R e f g d := by
    unfold R residue
    rw [h1, h2, h3]
  have hsq : R e f g d ^ 2 = 1 := by
    unfold R
    rw [mul_pow, mul_pow, resSq, resSq, resSq, one_mul, one_mul]
  rw [hA, hB, hr, mul_mul_mul_comm, ← pow_two, hsq, one_mul]
  unfold S
  rw [convertRise a b hb, convertRise b c hc, convertRise c d hd,
      convertRise e f hf, convertRise f g hg, convertRise g d hd]
  simpa only [returns, decide_eq_true_eq] using
    paths (decide (a < 0)) (decide (b < 0)) (decide (c < 0)) (decide (d < 0))
      (decide (e < 0)) (decide (f < 0)) (decide (g < 0)) hi
end Tetrahedral.Jacobi

/-! The certificate checks the complete arithmetic implication.
Its hypotheses are supplied by the basis and form arguments in Proof.md.
-/
namespace Tetrahedral
open Minors Jacobi
set_option maxHeartbeats 2000000

structure Gram where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  k : ℤ
  h : ℤ
  i : ℤ
  j : ℤ

namespace Gram
variable (A : Gram)
def two := d2 A.a A.b A.e
def three := d3 A.a A.b A.c A.e A.f A.h
def four := d4 A.a A.b A.c A.d A.e A.f A.k A.h A.i A.j
def cross := off3 A.a A.b A.c A.d A.e A.f A.k A.i
def index := negCount A.a A.two A.three A.four

structure Good : Prop where
  oa : A.a.natAbs % 2 = 1
  ob : A.two.natAbs % 2 = 1
  oc : A.three.natAbs % 2 = 1
  od : A.four.natAbs % 2 = 1
  ab : A.a.gcd A.two.natAbs = 1
  bc : A.two.gcd A.three.natAbs = 1
  cd : A.three.gcd A.four.natAbs = 1

lemma crossCoprime (x y z t s : ℤ)
    (h : x*z = y*t - s^2)
    (h1 : x.gcd y.natAbs = 1) (h2 : y.gcd z.natAbs = 1) :
    s.gcd y.natAbs = 1 := by
  change Nat.gcd s.natAbs y.natAbs = 1
  by_contra hn
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨hs, hy⟩ := Nat.dvd_gcd_iff.mp hp'
  have hxz : (p:ℤ) ∣ x*z := by
    rw [h]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hy) _)
      (dvd_pow (Int.natCast_dvd.mpr hs) (by decide : 2 ≠ 0))
  rcases hp.dvd_mul.mp (by simpa only [Int.natAbs_mul] using
      (Int.natCast_dvd.mp hxz)) with hx|hz
  · exact hp.not_dvd_one (h1 ▸ (Nat.dvd_gcd hx hy : p ∣ x.gcd y.natAbs))
  · exact hp.not_dvd_one (h2 ▸ (Nat.dvd_gcd hy hz : p ∣ y.gcd z.natAbs))

theorem evaluated (h : A.Good) :
    J A.three A.four = R A.a A.two A.three A.four * S A.a A.two A.three A.four := by
  have h1 : 1*A.two = A.a*A.e - A.b^2 := border1 _ _ _
  have h2 : A.a*A.three = A.two * d2 A.a A.c A.h - (A.a*A.f-A.b*A.c)^2 :=
    border2 _ _ _ _ _ _
  have h3 : A.two*A.four = A.three * d3 A.a A.b A.d A.e A.k A.j - A.cross^2 :=
    border3 _ _ _ _ _ _ _ _ _ _
  exact chain _ _ _ _ _ _ _ _ _ _ h.oa h.ob h.oc h.od h.ab h.bc
    (crossCoprime _ _ _ _ _ h1 (by simp) h.ab)
    (crossCoprime _ _ _ _ _ h2 h.ab h.bc)
    (crossCoprime _ _ _ _ _ h3 h.bc h.cd)
    (by simpa using h1) h2 h3

lemma nz (x : ℤ) (hx : x.natAbs % 2 = 1) : x ≠ 0 := by omega

/-- A is the prepared Gram matrix of pi, B of -u*pi. The index counts
negative pivots. The quotient determinant relation uses the change-of-basis
determinant s on the three-dimensional quotient modulo the prime. -/
theorem sign_of_certificate (B : Gram) (r s : ℤ)
    (ha : A.Good) (hb : B.Good) (hd : B.four = A.four)
    (h1 : A.a % 4 = B.a % 4) (h2 : A.two % 4 = B.two % 4)
    (h3 : A.three % 4 = B.three % 4) (hi : A.index + B.index = 4)
    (hs : s.gcd A.four.natAbs = 1)
    (hq : B.three * (-r) ≡ A.three * s^2 [ZMOD (A.four.natAbs : ℤ)]) :
    jacobiSym (-r) A.four.natAbs = if A.four < 0 then -1 else 1 := by
  have hB := B.evaluated hb
  unfold index at hi
  rw [hd] at hB hi
  have hsign := compareChains A.a A.two A.three B.a B.two B.three A.four
    (nz _ ha.ob) (nz _ ha.oc) (nz _ hb.ob) (nz _ hb.oc) (nz _ ha.od)
    h1 h2 h3 hi (A.evaluated ha) hB
  have hmul : J B.three A.four * J (-r) A.four = J A.three A.four := by
    unfold J
    rw [← jacobiSym.mul_left, jacobiSym.mod_left' hq, jacobiSym.mul_left,
        jacobiSym.sq_one' hs, mul_one]
  have hg := hb.cd
  rw [hd] at hg
  have hsq : J B.three A.four ^ 2 = 1 := jacobiSym.sq_one hg
  rw [← hsign, ← hmul, mul_comm _ (J B.three A.four), ← mul_assoc, ← pow_two, hsq, one_mul]
  rfl
end Gram
end Tetrahedral

open Tetrahedral

-- Norm witness in t=u-2 coordinates: 7 - 2*t.
example : jacobiSym (-305) 599 = 1 := by
  let A : Gram := ⟨-17, -36, -19, 29, -35, -41, 68, -21, 33, -50⟩
  let B : Gram := ⟨-157, 112, 161, -102, -79, -115, 69, -165, 107, -64⟩
  have ha : A.Good := by constructor <;> decide +revert
  have hb : B.Good := by constructor <;> decide +revert
  have h := Gram.sign_of_certificate A B 305 246 ha hb
    (by clear ha hb; decide +revert) (by clear ha hb; decide +revert) (by clear ha hb; decide +revert) (by clear ha hb; decide +revert)
    (by clear ha hb; decide +revert) (by clear ha hb; decide +revert) (by clear ha hb; decide +revert)
  exact h

-- Norm witness in t=u-2 coordinates: t**3 - 6*t - 2.
example : jacobiSym (-198) 241 = (-1 : ℤ) := by
  let A : Gram := ⟨13, 33, 59, 8, 126, 227, 20, 404, 36, 5⟩
  let B : Gram := ⟨-323, -341, 172, -441, -362, 183, -468, -96, 237, -605⟩
  have ha : A.Good := by constructor <;> decide +revert
  have hb : B.Good := by constructor <;> decide +revert
  have h := Gram.sign_of_certificate A B 198 106 ha hb
    (by clear ha hb; decide +revert) (by clear ha hb; decide +revert) (by clear ha hb; decide +revert) (by clear ha hb; decide +revert)
    (by clear ha hb; decide +revert) (by clear ha hb; decide +revert) (by clear ha hb; decide +revert)
  exact h

/-! ## Preparation of a form: consecutive leading minors made coprime -/
namespace Tetrahedral
open Minors Jacobi

/-- Value at `(1, x, y, z)` of the quadratic form with symmetric matrix
`[[A,B,C,D],[B,E,F,K],[C,F,H,I],[D,K,I,J]]`. -/
def quad {R : Type*} [CommRing R] (A B C D E F K H I J x y z : R) : R :=
  A + 2*B*x + 2*C*y + 2*D*z + E*x^2 + 2*F*x*y + 2*K*x*z + H*y^2 + 2*I*y*z + J*z^2

theorem polar {k : Type*} [Field k] (h2 : (2:k) ≠ 0) (A B C D E F K H I J : k)
    (h : ∀ x y z : k, quad A B C D E F K H I J x y z = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0 ∧ K = 0 ∧ H = 0 ∧ I = 0 ∧ J = 0 := by
  have h000 := h 0 0 0
  have h100 := h 1 0 0
  have hm00 := h (-1) 0 0
  have h010 := h 0 1 0
  have h0m0 := h 0 (-1) 0
  have h001 := h 0 0 1
  have h00m := h 0 0 (-1)
  have h110 := h 1 1 0
  have h101 := h 1 0 1
  have h011 := h 0 1 1
  simp only [quad] at h000 h100 hm00 h010 h0m0 h001 h00m h110 h101 h011
  have z2 : ∀ t : k, 2 * t = 0 → t = 0 := fun t ht => (mul_eq_zero.mp ht).resolve_left h2
  have hA : A = 0 := by linear_combination h000
  have hB : B = 0 := z2 _ (z2 _ (by linear_combination h100 - hm00))
  have hE : E = 0 := z2 _ (by linear_combination h100 + hm00 - 2 * h000)
  have hC : C = 0 := z2 _ (z2 _ (by linear_combination h010 - h0m0))
  have hH : H = 0 := z2 _ (by linear_combination h010 + h0m0 - 2 * h000)
  have hD : D = 0 := z2 _ (z2 _ (by linear_combination h001 - h00m))
  have hJ : J = 0 := z2 _ (by linear_combination h001 + h00m - 2 * h000)
  have hF : F = 0 := z2 _ (by linear_combination h110 - h100 - h010 + h000)
  have hK : K = 0 := z2 _ (by linear_combination h101 - h100 - h001 + h000)
  have hI : I = 0 := z2 _ (by linear_combination h011 - h010 - h001 + h000)
  exact ⟨hA, hB, hC, hD, hE, hF, hK, hH, hI, hJ⟩

theorem local_nonzero (ℓ : ℕ) (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (A B C D E F K H I J : ℤ)
    (hn : ¬ ((ℓ:ℤ) ∣ A ∧ (ℓ:ℤ) ∣ B ∧ (ℓ:ℤ) ∣ C ∧ (ℓ:ℤ) ∣ D ∧ (ℓ:ℤ) ∣ E ∧ (ℓ:ℤ) ∣ F ∧ (ℓ:ℤ) ∣ K ∧
      (ℓ:ℤ) ∣ H ∧ (ℓ:ℤ) ∣ I ∧ (ℓ:ℤ) ∣ J)) :
    ∃ x y z : ℤ, ¬ (ℓ:ℤ) ∣ quad A B C D E F K H I J x y z := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  by_contra hcon
  push Not at hcon
  apply hn
  have two_ne : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have h' : ((2:ℤ) : ZMod ℓ) = 0 := by exact_mod_cast h
    have hd : (ℓ:ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 ℓ).mp h'
    have hd' : ℓ ∣ 2 := by exact_mod_cast hd
    have h3 := Nat.le_of_dvd (by norm_num) hd'
    have h4 := hℓ.two_le
    omega
  have key : ∀ x y z : ZMod ℓ, quad (A : ZMod ℓ) B C D E F K H I J x y z = 0 := by
    intro x y z
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr (hcon x y z)
    simp only [quad] at h0 ⊢
    push_cast at h0
    exact h0
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := polar two_ne _ _ _ _ _ _ _ _ _ _ key
  have cv : ∀ t : ℤ, (t : ZMod ℓ) = 0 → (ℓ:ℤ) ∣ t :=
    fun t ht => (ZMod.intCast_zmod_eq_zero_iff_dvd t ℓ).mp ht
  exact ⟨cv _ a1, cv _ a2, cv _ a3, cv _ a4, cv _ a5, cv _ a6, cv _ a7, cv _ a8, cv _ a9, cv _ a10⟩

theorem quad_congr (A B C D E F K H I J : ℤ) (m x y z x' y' z' : ℤ)
    (hx : m ∣ x' - x) (hy : m ∣ y' - y) (hz : m ∣ z' - z) :
    m ∣ quad A B C D E F K H I J x' y' z' - quad A B C D E F K H I J x y z := by
  obtain ⟨tx, hx⟩ := hx
  obtain ⟨ty, hy⟩ := hy
  obtain ⟨tz, hz⟩ := hz
  have ex : x' = x + m * tx := by linarith
  have ey : y' = y + m * ty := by linarith
  have ez : z' = z + m * tz := by linarith
  rw [ex, ey, ez]
  exact ⟨2*B*tx + 2*C*ty + 2*D*tz + E*(2*x*tx + m*tx^2) + 2*F*(x*ty + y*tx + m*tx*ty)
    + 2*K*(x*tz + z*tx + m*tx*tz) + H*(2*y*ty + m*ty^2) + 2*I*(y*tz + z*ty + m*ty*tz)
    + J*(2*z*tz + m*tz^2), by simp only [quad]; ring⟩

theorem crt2 (M ℓ : ℤ) (h : IsCoprime M ℓ) (x x0 : ℤ) :
    ∃ x' : ℤ, M ∣ x' - x ∧ ℓ ∣ x' - x0 := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨x * (v * ℓ) + x0 * (u * M), ⟨u * (x0 - x), ?_⟩, ⟨v * (x - x0), ?_⟩⟩
  · linear_combination x * huv
  · linear_combination x0 * huv

theorem crt_set (A B C D E F K H I J : ℤ) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, ℓ.Prime ∧ ℓ ≠ 2 ∧ ¬ ((ℓ:ℤ) ∣ A ∧ (ℓ:ℤ) ∣ B ∧ (ℓ:ℤ) ∣ C ∧ (ℓ:ℤ) ∣ D ∧ (ℓ:ℤ) ∣ E ∧ (ℓ:ℤ) ∣ F ∧ (ℓ:ℤ) ∣ K ∧
      (ℓ:ℤ) ∣ H ∧ (ℓ:ℤ) ∣ I ∧ (ℓ:ℤ) ∣ J)) :
    ∃ x y z : ℤ, (4:ℤ) ∣ x ∧ (4:ℤ) ∣ y ∧ (4:ℤ) ∣ z ∧
      ∀ ℓ ∈ S, ¬ (ℓ:ℤ) ∣ quad A B C D E F K H I J x y z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, 0, dvd_zero _, dvd_zero _, dvd_zero _, by simp⟩
  | insert ℓ S hℓS ih =>
    obtain ⟨x, y, z, hx, hy, hz, hgood⟩ := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    obtain ⟨hℓ, hℓ2, hℓn⟩ := hS ℓ (Finset.mem_insert_self ℓ S)
    obtain ⟨x0, y0, z0, h0⟩ := local_nonzero ℓ hℓ hℓ2 A B C D E F K H I J hℓn
    have h4 : Nat.Coprime 4 ℓ := by
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hℓ]
      intro hd
      have hd2 : ℓ ∣ 2 := hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 from hd)
      exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hd2)
    have hprod : Nat.Coprime (∏ q ∈ S, q) ℓ := by
      apply Nat.Coprime.prod_left
      intro q hq
      exact (Nat.coprime_primes (hS q (Finset.mem_insert_of_mem hq)).1 hℓ).mpr
        (fun h => hℓS (h ▸ hq))
    have hcop : IsCoprime (((4 * ∏ q ∈ S, q : ℕ)) : ℤ) (ℓ : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      exact Nat.coprime_mul_iff_left.mpr ⟨h4, hprod⟩
    obtain ⟨x', hx1, hx2⟩ := crt2 _ _ hcop x x0
    obtain ⟨y', hy1, hy2⟩ := crt2 _ _ hcop y y0
    obtain ⟨z', hz1, hz2⟩ := crt2 _ _ hcop z z0
    have h4M : (4:ℤ) ∣ (((4 * ∏ q ∈ S, q : ℕ)) : ℤ) :=
      ⟨((∏ q ∈ S, q : ℕ) : ℤ), by push_cast; ring⟩
    have hqM : ∀ q ∈ S, (q:ℤ) ∣ (((4 * ∏ q ∈ S, q : ℕ)) : ℤ) := fun q hq =>
      Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun q => q) hq) 4)
    refine ⟨x', y', z', ?_, ?_, ?_, ?_⟩
    · have h := dvd_add (h4M.trans hx1) hx
      simpa using h
    · have h := dvd_add (h4M.trans hy1) hy
      simpa using h
    · have h := dvd_add (h4M.trans hz1) hz
      simpa using h
    · intro q hq
      rcases Finset.mem_insert.mp hq with h | hq'
      · rw [h]
        intro hd
        have hc := quad_congr A B C D E F K H I J (ℓ:ℤ) x0 y0 z0 x' y' z' hx2 hy2 hz2
        have h5 := dvd_sub hd hc
        rw [sub_sub_cancel] at h5
        exact h0 h5
      · intro hd
        have hc := quad_congr A B C D E F K H I J (q:ℤ) x y z x' y' z'
          ((hqM q hq').trans hx1) ((hqM q hq').trans hy1) ((hqM q hq').trans hz1)
        have h5 := dvd_sub hd hc
        rw [sub_sub_cancel] at h5
        exact hgood q hq' h5

theorem gcd_parts (q : ℕ) (m n : ℤ) (h : q ∣ Int.gcd m n) : (q:ℤ) ∣ m ∧ (q:ℤ) ∣ n :=
  ⟨(Int.natCast_dvd_natCast.mpr h).trans (Int.gcd_dvd_left _ _),
   (Int.natCast_dvd_natCast.mpr h).trans (Int.gcd_dvd_right _ _)⟩

theorem gcd_one_not_dvd (ℓ : ℕ) (hℓ : ℓ.Prime) (v : ℤ) (N : ℕ) (h : Int.gcd v N = 1)
    (hN : ℓ ∣ N) : ¬ (ℓ:ℤ) ∣ v := by
  intro hv
  have h1 : ℓ ∣ v.natAbs := Int.natCast_dvd.mp hv
  have h3 : ℓ ∣ Nat.gcd v.natAbs N := Nat.dvd_gcd h1 hN
  have h4 : Int.gcd v N = Nat.gcd v.natAbs N := by simp [Int.gcd]
  rw [← h4, h] at h3
  exact hℓ.one_lt.ne' (Nat.dvd_one.mp h3)

theorem gcd_of_dvd (u : ℤ) (N M : ℕ) (h : Int.gcd u N = 1) (hM : M ∣ N) : Int.gcd u M = 1 := by
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨h1, h2⟩ := gcd_parts q u M hqd
  exact gcd_one_not_dvd q hq u N h ((Int.natCast_dvd_natCast.mp h2).trans hM) h1

theorem gcd_swap (u v : ℤ) (h : Int.gcd u v.natAbs = 1) : Int.gcd v u.natAbs = 1 := by
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨h1, h2⟩ := gcd_parts q v u.natAbs hqd
  exact gcd_one_not_dvd q hq u v.natAbs h (Int.natCast_dvd.mp h1)
    (Int.natCast_dvd.mpr (Int.natCast_dvd_natCast.mp h2))

theorem crt_quad (A B C D E F K H I J : ℤ) (N : ℕ) (hN : N % 2 = 1)
    (hloc : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → ¬ ((ℓ:ℤ) ∣ A ∧ (ℓ:ℤ) ∣ B ∧ (ℓ:ℤ) ∣ C ∧ (ℓ:ℤ) ∣ D ∧ (ℓ:ℤ) ∣ E ∧ (ℓ:ℤ) ∣ F ∧ (ℓ:ℤ) ∣ K ∧
      (ℓ:ℤ) ∣ H ∧ (ℓ:ℤ) ∣ I ∧ (ℓ:ℤ) ∣ J)) :
    ∃ x y z : ℤ, (4:ℤ) ∣ x ∧ (4:ℤ) ∣ y ∧ (4:ℤ) ∣ z ∧
      Int.gcd (quad A B C D E F K H I J x y z) N = 1 := by
  obtain ⟨x, y, z, hx, hy, hz, hgood⟩ := crt_set A B C D E F K H I J N.primeFactors (by
    intro ℓ hℓ
    have hp := Nat.prime_of_mem_primeFactors hℓ
    have hd := Nat.dvd_of_mem_primeFactors hℓ
    refine ⟨hp, ?_, hloc ℓ hp hd⟩
    intro h2
    rw [h2] at hd
    omega)
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  by_contra hne
  obtain ⟨ℓ, hℓ, hℓd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨h1, h2⟩ := gcd_parts ℓ _ _ hℓd
  have h3 : ℓ ∣ N := Int.natCast_dvd_natCast.mp h2
  have hmem : ℓ ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, h3, by omega⟩
  exact hgood ℓ hmem h1

theorem not_sq_dvd (p : ℕ) (hp : p.Prime) (x : ℤ) (hx : x.natAbs = p) : ¬ (p:ℤ)^2 ∣ x := by
  intro h
  have h' : ((p^2 : ℕ) : ℤ) ∣ x := by push_cast; exact h
  have h1 : p^2 ∣ x.natAbs := Int.natCast_dvd.mp h'
  rw [hx, sq] at h1
  have h2 := Nat.le_of_dvd hp.pos h1
  have h3 := hp.two_le
  have h4 : p * 2 ≤ p * p := Nat.mul_le_mul_left p h3
  omega

theorem int_coprime_of_not_dvd (p : ℕ) (hp : p.Prime) (y : ℤ) (hy : ¬ (p:ℤ) ∣ y) :
    IsCoprime (p:ℤ) y := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨h1, h2⟩ := gcd_parts q _ _ hqd
  have h3 : q ∣ p := Int.natCast_dvd_natCast.mp h1
  have h4 : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp h3
  rw [h4] at h2
  exact hy h2

theorem sq_dvd_cancel (p : ℕ) (hp : p.Prime) (y x : ℤ) (hy : ¬ (p:ℤ) ∣ y)
    (h : (p:ℤ)^2 ∣ y * x) : (p:ℤ)^2 ∣ x :=
  ((int_coprime_of_not_dvd p hp y hy).pow_left).dvd_of_dvd_mul_left h

theorem sylv (a b c d e f k h i j : ℤ) :
    d3 (d2 a b e) (a*f - b*c) (a*k - b*d) (d2 a c h) (a*i - c*d) (d2 a d j) =
      a^2 * d4 a b c d e f k h i j := by
  unfold d2 d3 d4 d3
  ring

theorem rowexp (a b c d e f k h i j : ℤ) :
    a * d4 a b c d e f k h i j =
      d2 a b e * (a*h*j - a*i^2 - c^2*j + 2*c*d*i - d^2*h)
      + (a*f - b*c) * (-a*f*j + a*i*k + b*c*j - b*d*i - c*d*k + d^2*f)
      + (a*k - b*d) * (a*f*i - a*h*k - b*c*i + b*d*h + c^2*k - c*d*f) := by
  unfold d2 d4 d3
  ring

namespace Gram

def step1 (G : Gram) (x y z : ℤ) : Gram :=
  ⟨quad G.a G.b G.c G.d G.e G.f G.k G.h G.i G.j x y z,
   G.b + x*G.e + y*G.f + z*G.k, G.c + x*G.f + y*G.h + z*G.i, G.d + x*G.k + y*G.i + z*G.j,
   G.e, G.f, G.k, G.h, G.i, G.j⟩

def step2 (G : Gram) (y z : ℤ) : Gram :=
  ⟨G.a, G.b + y*G.c + z*G.d, G.c, G.d,
   G.e + 2*y*G.f + 2*z*G.k + y^2*G.h + 2*y*z*G.i + z^2*G.j,
   G.f + y*G.h + z*G.i, G.k + y*G.i + z*G.j, G.h, G.i, G.j⟩

def step3 (G : Gram) (z : ℤ) : Gram :=
  ⟨G.a, G.b, G.c + z*G.d, G.d, G.e, G.f + z*G.k, G.k,
   G.h + 2*z*G.i + z^2*G.j, G.i + z*G.j, G.j⟩

theorem step1_four (G : Gram) (x y z : ℤ) : (G.step1 x y z).four = G.four := by
  simp only [four, step1, quad, d4, d3]
  ring

theorem step2_four (G : Gram) (y z : ℤ) : (G.step2 y z).four = G.four := by
  simp only [four, step2, d4, d3]
  ring

theorem step3_four (G : Gram) (z : ℤ) : (G.step3 z).four = G.four := by
  simp only [four, step3, d4, d3]
  ring

theorem step2_two (G : Gram) (y z : ℤ) :
    (G.step2 y z).two = quad (d2 G.a G.b G.e) (G.a*G.f - G.b*G.c) (G.a*G.k - G.b*G.d) 0
      (d2 G.a G.c G.h) (G.a*G.i - G.c*G.d) 0 (d2 G.a G.d G.j) 0 0 y z 0 := by
  simp only [two, step2, quad, d2]
  ring

theorem step3_three (G : Gram) (z : ℤ) :
    (G.step3 z).three = quad G.three G.cross 0 0 (d3 G.a G.b G.d G.e G.k G.j) 0 0 0 0 0 z 0 0 := by
  simp only [three, cross, step3, quad, d3, off3]
  ring

/-- The entries modulo 4. -/
def red4 (G : Gram) : List (ZMod 4) :=
  [(G.a : ZMod 4), G.b, G.c, G.d, G.e, G.f, G.k, G.h, G.i, G.j]

theorem cast4 (x : ℤ) (h : (4:ℤ) ∣ x) : ((x:ℤ) : ZMod 4) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x 4).mpr (by exact_mod_cast h)

theorem red4_step1 (G : Gram) (x y z : ℤ) (hx : (4:ℤ) ∣ x) (hy : (4:ℤ) ∣ y) (hz : (4:ℤ) ∣ z) :
    red4 (G.step1 x y z) = red4 G := by
  have hx' := cast4 x hx
  have hy' := cast4 y hy
  have hz' := cast4 z hz
  simp only [red4, step1, quad]
  push_cast
  simp only [hx', hy', hz']
  ring_nf

theorem red4_step2 (G : Gram) (y z : ℤ) (hy : (4:ℤ) ∣ y) (hz : (4:ℤ) ∣ z) :
    red4 (G.step2 y z) = red4 G := by
  have hy' := cast4 y hy
  have hz' := cast4 z hz
  simp only [red4, step2]
  push_cast
  simp only [hy', hz']
  ring_nf

theorem red4_step3 (G : Gram) (z : ℤ) (hz : (4:ℤ) ∣ z) :
    red4 (G.step3 z) = red4 G := by
  have hz' := cast4 z hz
  simp only [red4, step3]
  push_cast
  simp only [hz']
  ring_nf

theorem red4_minors (G G' : Gram) (h : red4 G' = red4 G) :
    G'.a % 4 = G.a % 4 ∧ G'.two % 4 = G.two % 4 ∧ G'.three % 4 = G.three % 4 := by
  simp only [red4, List.cons.injEq, and_true] at h
  obtain ⟨ha, hb, hc, hd, he, hf, hk, hh, hi, hj⟩ := h
  have conv : ∀ u v : ℤ, ((u:ℤ) : ZMod 4) = (v : ZMod 4) → u % 4 = v % 4 := by
    intro u v huv
    have h1 := (ZMod.intCast_eq_intCast_iff' u v 4).mp huv
    exact_mod_cast h1
  refine ⟨conv _ _ ha, conv _ _ ?_, conv _ _ ?_⟩
  · simp only [two, d2]
    push_cast
    rw [ha, hb, he]
  · simp only [three, d3]
    push_cast
    rw [ha, hb, hc, he, hf, hh]

theorem prep1 (G : Gram) (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (hfour : G.four.natAbs = p) :
    ∃ x y z : ℤ, (4:ℤ) ∣ x ∧ (4:ℤ) ∣ y ∧ (4:ℤ) ∣ z ∧ ¬ (p:ℤ) ∣ (G.step1 x y z).a := by
  obtain ⟨x, y, z, hx, hy, hz, hg⟩ :=
    crt_quad G.a G.b G.c G.d G.e G.f G.k G.h G.i G.j p hodd (by
      intro ℓ hℓ hℓp
      have hℓe : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hℓp
      rw [hℓe]
      rintro ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩, ⟨e', he⟩, ⟨f', hf⟩, ⟨k', hk⟩, ⟨h', hh⟩,
        ⟨i', hi⟩, ⟨j', hj⟩⟩
      apply not_sq_dvd p hp G.four hfour
      refine ⟨(p:ℤ)^2 * d4 a' b' c' d' e' f' k' h' i' j', ?_⟩
      simp only [four, d4, d3]
      rw [ha, hb, hc, hd, he, hf, hk, hh, hi, hj]
      ring)
  exact ⟨x, y, z, hx, hy, hz, gcd_one_not_dvd p hp _ p hg dvd_rfl⟩

theorem prep2 (G : Gram) (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (hfour : G.four.natAbs = p)
    (oa : G.a.natAbs % 2 = 1) (hpa : ¬ (p:ℤ) ∣ G.a) :
    ∃ y z : ℤ, (4:ℤ) ∣ y ∧ (4:ℤ) ∣ z ∧
      Int.gcd (G.step2 y z).two ((p * G.a.natAbs : ℕ) : ℤ) = 1 := by
  obtain ⟨y, z, z3, hy, hz, -, hg⟩ :=
    crt_quad (d2 G.a G.b G.e) (G.a*G.f - G.b*G.c) (G.a*G.k - G.b*G.d) 0
      (d2 G.a G.c G.h) (G.a*G.i - G.c*G.d) 0 (d2 G.a G.d G.j) 0 0 (p * G.a.natAbs)
      (by rw [Nat.mul_mod, hodd, oa]) (by
      intro ℓ hℓ hd
      rintro ⟨h22, h23, h24, -, h33, h34, -, h44, -, -⟩
      have hℓi := Nat.prime_iff_prime_int.mp hℓ
      rcases (Nat.Prime.dvd_mul hℓ).mp hd with hlp | hla
      · have hℓe : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hlp
        rw [hℓe] at h22 h23 h24 h33 h34 h44
        obtain ⟨t22, e22⟩ := h22
        obtain ⟨t23, e23⟩ := h23
        obtain ⟨t24, e24⟩ := h24
        obtain ⟨t33, e33⟩ := h33
        obtain ⟨t34, e34⟩ := h34
        obtain ⟨t44, e44⟩ := h44
        have hs := sylv G.a G.b G.c G.d G.e G.f G.k G.h G.i G.j
        rw [e22, e23, e24, e33, e34, e44] at hs
        have hdv : (p:ℤ)^2 ∣ G.a^2 * G.four := ⟨p * d3 t22 t23 t24 t33 t34 t44, by
          show G.a^2 * d4 G.a G.b G.c G.d G.e G.f G.k G.h G.i G.j = _
          rw [← hs]
          simp only [d3]
          ring⟩
        have hpa2 : ¬ (p:ℤ) ∣ G.a^2 :=
          fun h => hpa ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)
        exact not_sq_dvd p hp G.four hfour (sq_dvd_cancel p hp _ _ hpa2 hdv)
      · have hla' : (ℓ:ℤ) ∣ G.a := Int.natCast_dvd.mpr hla
        have hb : (ℓ:ℤ) ∣ G.b := by
          apply hℓi.dvd_of_dvd_pow (n := 2)
          have h5 := dvd_sub (Dvd.dvd.mul_right hla' G.e) h22
          simpa [d2] using h5
        have hc : (ℓ:ℤ) ∣ G.c := by
          apply hℓi.dvd_of_dvd_pow (n := 2)
          have h5 := dvd_sub (Dvd.dvd.mul_right hla' G.h) h33
          simpa [d2] using h5
        have hdd : (ℓ:ℤ) ∣ G.d := by
          apply hℓi.dvd_of_dvd_pow (n := 2)
          have h5 := dvd_sub (Dvd.dvd.mul_right hla' G.j) h44
          simpa [d2] using h5
        have h4 : (ℓ:ℤ) ∣ G.four := by
          simp only [four, d4]
          exact dvd_sub (dvd_add (dvd_sub (Dvd.dvd.mul_right hla' _) (Dvd.dvd.mul_right hb _))
            (Dvd.dvd.mul_right hc _)) (Dvd.dvd.mul_right hdd _)
        have h6 : ℓ ∣ p := by
          have h7 := Int.natCast_dvd.mp h4
          rwa [hfour] at h7
        have hℓe := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp h6
        rw [hℓe] at hla'
        exact hpa hla')
  refine ⟨y, z, hy, hz, ?_⟩
  have e : (G.step2 y z).two = quad (d2 G.a G.b G.e) (G.a*G.f - G.b*G.c) (G.a*G.k - G.b*G.d) 0
      (d2 G.a G.c G.h) (G.a*G.i - G.c*G.d) 0 (d2 G.a G.d G.j) 0 0 y z z3 := by
    rw [step2_two]
    simp only [quad]
    ring
  rw [e]
  exact hg

theorem prep3 (G : Gram) (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (hfour : G.four.natAbs = p)
    (ob : G.two.natAbs % 2 = 1) (hpt : ¬ (p:ℤ) ∣ G.two)
    (hat : ∀ ℓ : ℕ, ℓ.Prime → (ℓ:ℤ) ∣ G.two → ¬ (ℓ:ℤ) ∣ G.a) :
    ∃ w : ℤ, (4:ℤ) ∣ w ∧ Int.gcd (G.step3 w).three ((p * G.two.natAbs : ℕ) : ℤ) = 1 := by
  obtain ⟨w, w2, w3, hw, -, -, hg⟩ :=
    crt_quad G.three G.cross 0 0 (d3 G.a G.b G.d G.e G.k G.j) 0 0 0 0 0 (p * G.two.natAbs)
      (by rw [Nat.mul_mod, hodd, ob]) (by
      intro ℓ hℓ hd
      rintro ⟨h33, h34, -, -, h44, -, -, -, -, -⟩
      have hℓi := Nat.prime_iff_prime_int.mp hℓ
      have hb3 : G.two * G.four = G.three * d3 G.a G.b G.d G.e G.k G.j - G.cross^2 :=
        border3 _ _ _ _ _ _ _ _ _ _
      rcases (Nat.Prime.dvd_mul hℓ).mp hd with hlp | hlt
      · have hℓe : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hlp
        rw [hℓe] at h33 h34 h44
        obtain ⟨t33, e33⟩ := h33
        obtain ⟨t34, e34⟩ := h34
        obtain ⟨t44, e44⟩ := h44
        have hdv : (p:ℤ)^2 ∣ G.two * G.four := ⟨t33 * t44 - t34^2, by
          rw [hb3, e33, e44, e34]
          ring⟩
        exact not_sq_dvd p hp G.four hfour (sq_dvd_cancel p hp _ _ hpt hdv)
      · have hlt' : (ℓ:ℤ) ∣ d2 G.a G.b G.e := Int.natCast_dvd.mpr hlt
        have hna : ¬ (ℓ:ℤ) ∣ G.a := hat ℓ hℓ hlt'
        have h23 : (ℓ:ℤ) ∣ G.a*G.f - G.b*G.c := by
          apply hℓi.dvd_of_dvd_pow (n := 2)
          have e := border2 G.a G.b G.c G.e G.f G.h
          have h5 : (ℓ:ℤ) ∣ d2 G.a G.b G.e * d2 G.a G.c G.h - G.a * d3 G.a G.b G.c G.e G.f G.h :=
            dvd_sub (Dvd.dvd.mul_right hlt' _) (Dvd.dvd.mul_left h33 _)
          rw [e, sub_sub_cancel] at h5
          exact h5
        have h24 : (ℓ:ℤ) ∣ G.a*G.k - G.b*G.d := by
          apply hℓi.dvd_of_dvd_pow (n := 2)
          have e := border2 G.a G.b G.d G.e G.k G.j
          have h5 : (ℓ:ℤ) ∣ d2 G.a G.b G.e * d2 G.a G.d G.j - G.a * d3 G.a G.b G.d G.e G.k G.j :=
            dvd_sub (Dvd.dvd.mul_right hlt' _) (Dvd.dvd.mul_left h44 _)
          rw [e, sub_sub_cancel] at h5
          exact h5
        have hr := rowexp G.a G.b G.c G.d G.e G.f G.k G.h G.i G.j
        have h8 : (ℓ:ℤ) ∣ G.a * G.four := by
          show (ℓ:ℤ) ∣ G.a * d4 G.a G.b G.c G.d G.e G.f G.k G.h G.i G.j
          rw [hr]
          exact dvd_add (dvd_add (Dvd.dvd.mul_right hlt' _) (Dvd.dvd.mul_right h23 _))
            (Dvd.dvd.mul_right h24 _)
        rcases hℓi.dvd_or_dvd h8 with h9 | h9
        · exact hna h9
        · have h6 : ℓ ∣ p := by
            have h7 := Int.natCast_dvd.mp h9
            rwa [hfour] at h7
          have hℓe := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp h6
          have hlt2 : (ℓ:ℤ) ∣ G.two := hlt'
          rw [hℓe] at hlt2
          exact hpt hlt2)
  refine ⟨w, hw, ?_⟩
  have e : (G.step3 w).three =
      quad G.three G.cross 0 0 (d3 G.a G.b G.d G.e G.k G.j) 0 0 0 0 0 w w2 w3 := by
    rw [step3_three]
    simp only [quad]
    ring
  rw [e]
  exact hg

/-- `G'` is reached from `G` by the three shears, all trivial modulo 4. -/
def Reach (G G' : Gram) : Prop :=
  ∃ x y z y' z' w : ℤ, (4:ℤ) ∣ x ∧ (4:ℤ) ∣ y ∧ (4:ℤ) ∣ z ∧ (4:ℤ) ∣ y' ∧ (4:ℤ) ∣ z' ∧ (4:ℤ) ∣ w ∧
    G' = ((G.step1 x y z).step2 y' z').step3 w

theorem prepare (G : Gram) (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (hfour : G.four.natAbs = p)
    (oa : G.a.natAbs % 2 = 1) (ob : G.two.natAbs % 2 = 1) (oc : G.three.natAbs % 2 = 1) :
    ∃ G' : Gram, Reach G G' ∧ G'.Good ∧ G'.four = G.four ∧ G'.a % 4 = G.a % 4 ∧
      G'.two % 4 = G.two % 4 ∧ G'.three % 4 = G.three % 4 := by
  obtain ⟨x, y, z, hx, hy, hz, hpa1⟩ := prep1 G p hp hodd hfour
  have c1 := red4_step1 G x y z hx hy hz
  have f1 := step1_four G x y z
  generalize hG1 : G.step1 x y z = G1 at c1 f1 hpa1
  have hfour1 : G1.four.natAbs = p := by rw [f1]; exact hfour
  have oa1 : G1.a.natAbs % 2 = 1 := by
    have h := (red4_minors G G1 c1).1
    omega
  obtain ⟨y', z', hy', hz', hg2⟩ := prep2 G1 p hp hodd hfour1 oa1 hpa1
  have c2 := red4_step2 G1 y' z' hy' hz'
  have f2 := step2_four G1 y' z'
  have a2 : (G1.step2 y' z').a = G1.a := rfl
  generalize hG2 : G1.step2 y' z' = G2 at c2 f2 hg2 a2
  have hfour2 : G2.four.natAbs = p := by rw [f2]; exact hfour1
  have c12 : red4 G2 = red4 G := c2.trans c1
  have ob2 : G2.two.natAbs % 2 = 1 := by
    have h := (red4_minors G G2 c12).2.1
    omega
  have hpt2 : ¬ (p:ℤ) ∣ G2.two := gcd_one_not_dvd p hp _ _ hg2 (dvd_mul_right p _)
  have hat2 : ∀ ℓ : ℕ, ℓ.Prime → (ℓ:ℤ) ∣ G2.two → ¬ (ℓ:ℤ) ∣ G2.a := by
    intro ℓ hℓ h1 h2
    rw [a2] at h2
    exact gcd_one_not_dvd ℓ hℓ _ _ hg2 (Dvd.dvd.mul_left (Int.natCast_dvd.mp h2) p) h1
  obtain ⟨w, hw, hg3⟩ := prep3 G2 p hp hodd hfour2 ob2 hpt2 hat2
  have c3 := red4_step3 G2 w hw
  have f3 := step3_four G2 w
  have a3 : (G2.step3 w).a = G2.a := rfl
  have t3 : (G2.step3 w).two = G2.two := rfl
  generalize hG3 : G2.step3 w = G3 at c3 f3 hg3 a3 t3
  have c123 : red4 G3 = red4 G := c3.trans c12
  obtain ⟨m1, m2, m3⟩ := red4_minors G G3 c123
  have hfour3 : G3.four.natAbs = p := by rw [f3]; exact hfour2
  refine ⟨G3, ⟨x, y, z, y', z', w, hx, hy, hz, hy', hz', hw, ?_⟩, ?_, ?_, m1, m2, m3⟩
  · rw [hG1, hG2, hG3]
  · refine ⟨by omega, by omega, by omega, by rw [hfour3]; exact hodd, ?_, ?_, ?_⟩
    · rw [a3, t3, a2]
      exact gcd_swap _ _ (gcd_of_dvd G2.two _ _ hg2 (dvd_mul_left _ p))
    · rw [t3]
      exact gcd_swap _ _ (gcd_of_dvd G3.three _ _ hg3 (dvd_mul_left _ p))
    · rw [hfour3]
      exact gcd_of_dvd G3.three _ _ hg3 (dvd_mul_right p _)
  · rw [f3, f2, f1]

end Gram
end Tetrahedral


/-! ## The relation between the third minors modulo p -/
namespace Tetrahedral
open Minors Matrix

section Poly
variable {R : Type*} [CommRing R]

def pd3 (a b c e f h : R) : R := a*(e*h-f*f)-b*(b*h-c*f)+c*(b*f-c*e)

def det3 (x0 x1 x2 y0 y1 y2 z0 z1 z2 : R) : R :=
  x0*(y1*z2 - y2*z1) - x1*(y0*z2 - y2*z0) + x2*(y0*z1 - y1*z0)

def bil (a b c d e f k h i j x0 x1 x2 x3 y0 y1 y2 y3 : R) : R :=
  x0*(a*y0 + b*y1 + c*y2 + d*y3) + x1*(b*y0 + e*y1 + f*y2 + k*y3)
  + x2*(c*y0 + f*y1 + h*y2 + i*y3) + x3*(d*y0 + k*y1 + i*y2 + j*y3)

def bil3 (a b c e f h x0 x1 x2 y0 y1 y2 : R) : R :=
  x0*(a*y0 + b*y1 + c*y2) + x1*(b*y0 + e*y1 + f*y2) + x2*(c*y0 + f*y1 + h*y2)

theorem bil_kernel (a b c d e f k h i j w0 w1 w2 : R)
    (h0 : a*w0 + b*w1 + c*w2 + d = 0) (h1 : b*w0 + e*w1 + f*w2 + k = 0)
    (h2 : c*w0 + f*w1 + h*w2 + i = 0) (h3 : d*w0 + k*w1 + i*w2 + j = 0)
    (x0 x1 x2 x3 y0 y1 y2 y3 : R) :
    bil a b c d e f k h i j x0 x1 x2 x3 y0 y1 y2 y3 =
      bil3 a b c e f h (x0 - x3*w0) (x1 - x3*w1) (x2 - x3*w2)
        (y0 - y3*w0) (y1 - y3*w1) (y2 - y3*w2) := by
  simp only [bil, bil3]
  linear_combination x3*((y0 - y3*w0)*h0 + (y1 - y3*w1)*h1 + (y2 - y3*w2)*h2)
    + y3*((x0 - x3*w0)*h0 + (x1 - x3*w1)*h1 + (x2 - x3*w2)*h2)
    + x3*y3*(w0*h0 + w1*h1 + w2*h2 + h3)

theorem gram3_det (a b c e f h x0 x1 x2 y0 y1 y2 z0 z1 z2 : R) :
    pd3 (bil3 a b c e f h x0 x1 x2 x0 x1 x2) (bil3 a b c e f h x0 x1 x2 y0 y1 y2)
        (bil3 a b c e f h x0 x1 x2 z0 z1 z2) (bil3 a b c e f h y0 y1 y2 y0 y1 y2)
        (bil3 a b c e f h y0 y1 y2 z0 z1 z2) (bil3 a b c e f h z0 z1 z2 z0 z1 z2) =
      pd3 a b c e f h * (det3 x0 x1 x2 y0 y1 y2 z0 z1 z2)^2 := by
  simp only [pd3, bil3, det3]
  ring

theorem kernel_three (a b c d e f k h i j w0 w1 w2 : R)
    (h0 : a*w0 + b*w1 + c*w2 + d = 0) (h1 : b*w0 + e*w1 + f*w2 + k = 0)
    (h2 : c*w0 + f*w1 + h*w2 + i = 0) (h3 : d*w0 + k*w1 + i*w2 + j = 0)
    (x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : R) :
    pd3 (bil a b c d e f k h i j x0 x1 x2 x3 x0 x1 x2 x3)
        (bil a b c d e f k h i j x0 x1 x2 x3 y0 y1 y2 y3)
        (bil a b c d e f k h i j x0 x1 x2 x3 z0 z1 z2 z3)
        (bil a b c d e f k h i j y0 y1 y2 y3 y0 y1 y2 y3)
        (bil a b c d e f k h i j y0 y1 y2 y3 z0 z1 z2 z3)
        (bil a b c d e f k h i j z0 z1 z2 z3 z0 z1 z2 z3) =
      pd3 a b c e f h * (det3 (x0 - x3*w0) (x1 - x3*w1) (x2 - x3*w2)
        (y0 - y3*w0) (y1 - y3*w1) (y2 - y3*w2) (z0 - z3*w0) (z1 - z3*w1) (z2 - z3*w2))^2 := by
  rw [bil_kernel a b c d e f k h i j w0 w1 w2 h0 h1 h2 h3 x0 x1 x2 x3 x0 x1 x2 x3,
    bil_kernel a b c d e f k h i j w0 w1 w2 h0 h1 h2 h3 x0 x1 x2 x3 y0 y1 y2 y3,
    bil_kernel a b c d e f k h i j w0 w1 w2 h0 h1 h2 h3 x0 x1 x2 x3 z0 z1 z2 z3,
    bil_kernel a b c d e f k h i j w0 w1 w2 h0 h1 h2 h3 y0 y1 y2 y3 y0 y1 y2 y3,
    bil_kernel a b c d e f k h i j w0 w1 w2 h0 h1 h2 h3 y0 y1 y2 y3 z0 z1 z2 z3,
    bil_kernel a b c d e f k h i j w0 w1 w2 h0 h1 h2 h3 z0 z1 z2 z3 z0 z1 z2 z3]
  exact gram3_det _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The moments `λ(π u^n)` of `π = a + b u + c u² + d u³`, where `λ` reads off the coefficient
of `u³`. -/
def mom (a b c d : R) : ℕ → R
  | 0 => d
  | 1 => c + 9*d
  | 2 => b + 9*c + 58*d
  | 3 => a + 9*b + 58*c + 329*d
  | 4 => 9*a + 58*b + 329*c + 1752*d
  | 5 => 58*a + 329*b + 1752*c + 9004*d
  | 6 => 329*a + 1752*b + 9004*c + 45288*d
  | 7 => 1752*a + 9004*b + 45288*c + 224699*d
  | _ => 0

/-- The quartic satisfied by `u = t + 2`. -/
def gp (r : R) : R := r^4 - 9*r^3 + 23*r^2 - 14*r + 1

theorem minor_rel (a b c d r : R) (hg : r^4 - 9*r^3 + 23*r^2 - 14*r + 1 = 0)
    (hπ : a + b*r + c*r^2 + d*r^3 = 0) :
    r * pd3 (mom a b c d 1) (mom a b c d 2) (mom a b c d 3) (mom a b c d 3) (mom a b c d 4)
        (mom a b c d 5) =
      pd3 (mom a b c d 0) (mom a b c d 1) (mom a b c d 2) (mom a b c d 2) (mom a b c d 3)
        (mom a b c d 4) := by
  simp only [mom, pd3]
  linear_combination (-a^2*r + a*b*r^2 - 9*a*b*r + a*c*r^3 - 35*a*c*r + a*d*r^4 - 150*a*d*r + a*d - b^2*r^3 + 9*b^2*r^2 - 23*b^2*r - 2*b*c*r^4 + 9*b*c*r^3 + 35*b*c*r^2 - 165*b*c*r - 2*b*c - 2*b*d*r^5 + 9*b*d*r^4 + 150*b*d*r^2 - 682*b*d*r - 9*b*d - c^2*r^5 + 35*c^2*r^3 - 278*c^2*r - 9*c^2 - 2*c*d*r^6 + 35*c*d*r^4 + 150*c*d*r^3 - c*d*r^2 - 2198*c*d*r - 81*c*d - d^2*r^7 + 150*d^2*r^4 - d^2*r^3 - 4177*d^2*r - 179*d^2) * hπ + (b^3 + 3*b^2*c*r + 9*b^2*c + 3*b^2*d*r^2 + 9*b^2*d*r + 35*b^2*d + 3*b*c^2*r^2 + 18*b*c^2*r + 23*b*c^2 + 6*b*c*d*r^3 + 36*b*c*d*r^2 + 116*b*c*d*r + 165*b*c*d + 3*b*d^2*r^4 + 18*b*d^2*r^3 + 93*b*d^2*r^2 + 165*b*d^2*r + 278*b*d^2 + c^3*r^3 + 9*c^3*r^2 + 23*c^3*r + 14*c^3 + 3*c^2*d*r^4 + 27*c^2*d*r^3 + 104*c^2*d*r^2 + 207*c^2*d*r + 125*c^2*d + 3*c*d^2*r^5 + 27*c*d^2*r^4 + 139*c*d^2*r^3 + 372*c*d^2*r^2 + 528*c*d^2*r + 313*c*d^2 + d^3*r^6 + 9*d^3*r^5 + 58*d^3*r^4 + 179*d^3*r^3 + 403*d^3*r^2 + 313*d^3*r + 173*d^3) * hg

theorem final_alg (n0 n1 n2 n3 n4 n5 r dx dy A3 E3 : R)
    (hA : A3 = pd3 n0 n1 n2 n2 n3 n4 * dx^2)
    (hE : E3 = pd3 (-n1) (-n2) (-n3) (-n3) (-n4) (-n5) * dy^2)
    (hmin : r * pd3 n1 n2 n3 n3 n4 n5 = pd3 n0 n1 n2 n2 n3 n4) :
    A3 * (E3 * (-r)) = (pd3 n0 n1 n2 n2 n3 n4 * dx * dy)^2 := by
  subst hA hE
  simp only [pd3] at hmin ⊢
  linear_combination ((n0*(n2*n4-n3*n3)-n1*(n1*n4-n2*n3)+n2*(n1*n3-n2*n2)) * dx^2 * dy^2) * hmin

end Poly

/-- The form `(x, y) ↦ λ(π x y)` in the basis `1, u, u², u³`. -/
def Bgram (a b c d : ℤ) : Gram :=
  ⟨mom a b c d 0, mom a b c d 1, mom a b c d 2, mom a b c d 3, mom a b c d 2, mom a b c d 3,
   mom a b c d 4, mom a b c d 4, mom a b c d 5, mom a b c d 6⟩

/-- The form `(x, y) ↦ λ(-u π x y)` in the basis `1, u, u², u³`. -/
def Cgram (a b c d : ℤ) : Gram :=
  ⟨-mom a b c d 1, -mom a b c d 2, -mom a b c d 3, -mom a b c d 4, -mom a b c d 3,
   -mom a b c d 4, -mom a b c d 5, -mom a b c d 5, -mom a b c d 6, -mom a b c d 7⟩

namespace Gram

def toMatrix (G : Gram) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![G.a, G.b, G.c, G.d; G.b, G.e, G.f, G.k; G.c, G.f, G.h, G.i; G.d, G.k, G.i, G.j]

def L1 (x y z : ℤ) : Matrix (Fin 4) (Fin 4) ℤ := !![1,0,0,0; x,1,0,0; y,0,1,0; z,0,0,1]
def L2 (y z : ℤ) : Matrix (Fin 4) (Fin 4) ℤ := !![1,0,0,0; 0,1,0,0; 0,y,1,0; 0,z,0,1]
def L3 (z : ℤ) : Matrix (Fin 4) (Fin 4) ℤ := !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,z,1]

theorem step1_toMatrix (G : Gram) (x y z : ℤ) :
    (G.step1 x y z).toMatrix = (L1 x y z)ᵀ * G.toMatrix * L1 x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix, L1, step1, quad, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem step2_toMatrix (G : Gram) (y z : ℤ) :
    (G.step2 y z).toMatrix = (L2 y z)ᵀ * G.toMatrix * L2 y z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix, L2, step2, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem step3_toMatrix (G : Gram) (z : ℤ) :
    (G.step3 z).toMatrix = (L3 z)ᵀ * G.toMatrix * L3 z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix, L3, step3, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- `G` is the Gram matrix of the form `M` in some family of four integer vectors. -/
def Rep (G : Gram) (M : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  ∃ X : Matrix (Fin 4) (Fin 4) ℤ, G.toMatrix = Xᵀ * M * X

theorem Rep.step {G G' : Gram} {M : Matrix (Fin 4) (Fin 4) ℤ} (h : Rep G M)
    (L : Matrix (Fin 4) (Fin 4) ℤ) (hG' : G'.toMatrix = Lᵀ * G.toMatrix * L) : Rep G' M := by
  obtain ⟨X, hG⟩ := h
  refine ⟨X * L, ?_⟩
  rw [hG', hG, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem Rep.reach {G G' : Gram} {M : Matrix (Fin 4) (Fin 4) ℤ} (h : Rep G M)
    (hr : Reach G G') : Rep G' M := by
  obtain ⟨x, y, z, y', z', w, -, -, -, -, -, -, rfl⟩ := hr
  exact ((h.step _ (step1_toMatrix G x y z)).step _ (step2_toMatrix _ y' z')).step _
    (step3_toMatrix _ w)

theorem rep_entries (G M : Gram) (X : Matrix (Fin 4) (Fin 4) ℤ)
    (h : G.toMatrix = Xᵀ * M.toMatrix * X) :
    G.a = bil M.a M.b M.c M.d M.e M.f M.k M.h M.i M.j (X 0 0) (X 1 0) (X 2 0) (X 3 0) (X 0 0) (X 1 0) (X 2 0) (X 3 0) ∧
    G.b = bil M.a M.b M.c M.d M.e M.f M.k M.h M.i M.j (X 0 0) (X 1 0) (X 2 0) (X 3 0) (X 0 1) (X 1 1) (X 2 1) (X 3 1) ∧
    G.c = bil M.a M.b M.c M.d M.e M.f M.k M.h M.i M.j (X 0 0) (X 1 0) (X 2 0) (X 3 0) (X 0 2) (X 1 2) (X 2 2) (X 3 2) ∧
    G.e = bil M.a M.b M.c M.d M.e M.f M.k M.h M.i M.j (X 0 1) (X 1 1) (X 2 1) (X 3 1) (X 0 1) (X 1 1) (X 2 1) (X 3 1) ∧
    G.f = bil M.a M.b M.c M.d M.e M.f M.k M.h M.i M.j (X 0 1) (X 1 1) (X 2 1) (X 3 1) (X 0 2) (X 1 2) (X 2 2) (X 3 2) ∧
    G.h = bil M.a M.b M.c M.d M.e M.f M.k M.h M.i M.j (X 0 2) (X 1 2) (X 2 2) (X 3 2) (X 0 2) (X 1 2) (X 2 2) (X 3 2) := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e02 := congrFun (congrFun h 0) 2
  have e11 := congrFun (congrFun h 1) 1
  have e12 := congrFun (congrFun h 1) 2
  have e22 := congrFun (congrFun h 2) 2
  simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_four] at e00 e01 e02 e11 e12 e22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [bil]
  · linear_combination e00
  · linear_combination e01
  · linear_combination e02
  · linear_combination e11
  · linear_combination e12
  · linear_combination e22

theorem three_cast {F : Type*} [CommRing F] (G M : Gram) (X : Matrix (Fin 4) (Fin 4) ℤ)
    (h : G.toMatrix = Xᵀ * M.toMatrix * X) (w0 w1 w2 : F)
    (h0 : (M.a:F)*w0 + M.b*w1 + M.c*w2 + M.d = 0) (h1 : (M.b:F)*w0 + M.e*w1 + M.f*w2 + M.k = 0)
    (h2 : (M.c:F)*w0 + M.f*w1 + M.h*w2 + M.i = 0) (h3 : (M.d:F)*w0 + M.k*w1 + M.i*w2 + M.j = 0) :
    ((G.three : ℤ) : F) = pd3 (M.a:F) M.b M.c M.e M.f M.h *
      (det3 (((X 0 0 : ℤ) : F) - ((X 3 0 : ℤ) : F) * w0) (((X 1 0 : ℤ) : F) - ((X 3 0 : ℤ) : F) * w1) (((X 2 0 : ℤ) : F) - ((X 3 0 : ℤ) : F) * w2) (((X 0 1 : ℤ) : F) - ((X 3 1 : ℤ) : F) * w0) (((X 1 1 : ℤ) : F) - ((X 3 1 : ℤ) : F) * w1) (((X 2 1 : ℤ) : F) - ((X 3 1 : ℤ) : F) * w2) (((X 0 2 : ℤ) : F) - ((X 3 2 : ℤ) : F) * w0) (((X 1 2 : ℤ) : F) - ((X 3 2 : ℤ) : F) * w1) (((X 2 2 : ℤ) : F) - ((X 3 2 : ℤ) : F) * w2))^2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := rep_entries G M X h
  rw [← kernel_three (M.a:F) M.b M.c M.d M.e M.f M.k M.h M.i M.j w0 w1 w2 h0 h1 h2 h3]
  have e : G.three = d3 G.a G.b G.c G.e G.f G.h := rfl
  rw [e, a1, a2, a3, a4, a5, a6]
  simp only [d3, pd3, bil]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
theorem three_rel (p : ℕ) [Fact p.Prime] (a b c d r : ℤ)
    (hg : (p:ℤ) ∣ r^4 - 9*r^3 + 23*r^2 - 14*r + 1)
    (hπ : (p:ℤ) ∣ a + b*r + c*r^2 + d*r^3) (A E : Gram) (X Y : Matrix (Fin 4) (Fin 4) ℤ)
    (hA : A.toMatrix = Xᵀ * (Bgram a b c d).toMatrix * X)
    (hE : E.toMatrix = Yᵀ * (Cgram a b c d).toMatrix * Y) :
    ∃ s : ℤ, (p:ℤ) ∣ A.three * (E.three * (-r)) - s^2 := by
  have hg' : (r:ZMod p)^4 - 9*r^3 + 23*r^2 - 14*r + 1 = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hg
    push_cast at h
    exact h
  have hπ' : (a:ZMod p) + b*r + c*r^2 + d*r^3 = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hπ
    push_cast at h
    exact h
  have kB0 : (((Bgram a b c d).a : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p) + (((Bgram a b c d).b : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p) + (((Bgram a b c d).c : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p) + (((Bgram a b c d).d : ℤ) : ZMod p) = 0 := by
    simp only [Bgram, mom]; push_cast; linear_combination hπ'
  have kB1 : (((Bgram a b c d).b : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p) + (((Bgram a b c d).e : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p) + (((Bgram a b c d).f : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p) + (((Bgram a b c d).k : ℤ) : ZMod p) = 0 := by
    simp only [Bgram, mom]; push_cast; linear_combination (r:ZMod p) * hπ' + (-(d:ZMod p)) * hg'
  have kB2 : (((Bgram a b c d).c : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p) + (((Bgram a b c d).f : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p) + (((Bgram a b c d).h : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p) + (((Bgram a b c d).i : ℤ) : ZMod p) = 0 := by
    simp only [Bgram, mom]; push_cast; linear_combination (r:ZMod p)^2 * hπ' + (-(c:ZMod p) - d*r - 9*d) * hg'
  have kB3 : (((Bgram a b c d).d : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p) + (((Bgram a b c d).k : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p) + (((Bgram a b c d).i : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p) + (((Bgram a b c d).j : ℤ) : ZMod p) = 0 := by
    simp only [Bgram, mom]; push_cast; linear_combination (r:ZMod p)^3 * hπ' + (-(b:ZMod p) - c*r - 9*c - d*r^2 - 9*d*r - 58*d) * hg'
  have kC0 : (((Cgram a b c d).a : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p) + (((Cgram a b c d).b : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p) + (((Cgram a b c d).c : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p) + (((Cgram a b c d).d : ℤ) : ZMod p) = 0 := by
    simp only [Cgram, mom]; push_cast; linear_combination (-1) * ((r:ZMod p) * hπ' + (-(d:ZMod p)) * hg')
  have kC1 : (((Cgram a b c d).b : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p) + (((Cgram a b c d).e : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p) + (((Cgram a b c d).f : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p) + (((Cgram a b c d).k : ℤ) : ZMod p) = 0 := by
    simp only [Cgram, mom]; push_cast; linear_combination (-1) * ((r:ZMod p)^2 * hπ' + (-(c:ZMod p) - d*r - 9*d) * hg')
  have kC2 : (((Cgram a b c d).c : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p) + (((Cgram a b c d).f : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p) + (((Cgram a b c d).h : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p) + (((Cgram a b c d).i : ℤ) : ZMod p) = 0 := by
    simp only [Cgram, mom]; push_cast; linear_combination (-1) * ((r:ZMod p)^3 * hπ' + (-(b:ZMod p) - c*r - 9*c - d*r^2 - 9*d*r - 58*d) * hg')
  have kC3 : (((Cgram a b c d).d : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p) + (((Cgram a b c d).k : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p) + (((Cgram a b c d).i : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p) + (((Cgram a b c d).j : ℤ) : ZMod p) = 0 := by
    simp only [Cgram, mom]; push_cast; linear_combination (-1) * ((9*(r:ZMod p)^3 - 23*r^2 + 14*r - 1) * hπ' + (-9*(b:ZMod p) - 9*c*r - 58*c - 9*d*r^2 - 58*d*r - 329*d) * hg')
  have eA := three_cast A (Bgram a b c d) X hA _ _ _ kB0 kB1 kB2 kB3
  have eE := three_cast E (Cgram a b c d) Y hE _ _ _ kC0 kC1 kC2 kC3
  have hBm : pd3 (((Bgram a b c d).a : ℤ) : ZMod p) (((Bgram a b c d).b : ℤ) : ZMod p) (((Bgram a b c d).c : ℤ) : ZMod p) (((Bgram a b c d).e : ℤ) : ZMod p) (((Bgram a b c d).f : ℤ) : ZMod p) (((Bgram a b c d).h : ℤ) : ZMod p) = pd3 (mom (a:ZMod p) b c d 0) (mom (a:ZMod p) b c d 1) (mom (a:ZMod p) b c d 2) (mom (a:ZMod p) b c d 2) (mom (a:ZMod p) b c d 3) (mom (a:ZMod p) b c d 4) := by
    simp only [Bgram, mom, pd3]; push_cast; ring
  have hCm : pd3 (((Cgram a b c d).a : ℤ) : ZMod p) (((Cgram a b c d).b : ℤ) : ZMod p) (((Cgram a b c d).c : ℤ) : ZMod p) (((Cgram a b c d).e : ℤ) : ZMod p) (((Cgram a b c d).f : ℤ) : ZMod p) (((Cgram a b c d).h : ℤ) : ZMod p) = pd3 (-(mom (a:ZMod p) b c d 1)) (-(mom (a:ZMod p) b c d 2)) (-(mom (a:ZMod p) b c d 3)) (-(mom (a:ZMod p) b c d 3)) (-(mom (a:ZMod p) b c d 4)) (-(mom (a:ZMod p) b c d 5)) := by
    simp only [Cgram, mom, pd3]; push_cast; ring
  rw [hBm] at eA
  rw [hCm] at eE
  have fin := final_alg _ _ _ _ _ _ (r:ZMod p) _ _ _ _ eA eE (minor_rel _ _ _ _ _ hg' hπ')
  refine ⟨d3 (Bgram a b c d).a (Bgram a b c d).b (Bgram a b c d).c (Bgram a b c d).e (Bgram a b c d).f (Bgram a b c d).h * (det3 (X 0 0 - X 3 0 * (r^3 - 9*r^2 + 23*r - 14)) (X 1 0 - X 3 0 * (r^2 - 9*r + 23)) (X 2 0 - X 3 0 * (r - 9)) (X 0 1 - X 3 1 * (r^3 - 9*r^2 + 23*r - 14)) (X 1 1 - X 3 1 * (r^2 - 9*r + 23)) (X 2 1 - X 3 1 * (r - 9)) (X 0 2 - X 3 2 * (r^3 - 9*r^2 + 23*r - 14)) (X 1 2 - X 3 2 * (r^2 - 9*r + 23)) (X 2 2 - X 3 2 * (r - 9))) * (det3 (Y 0 0 - Y 3 0 * (r^3 - 9*r^2 + 23*r - 14)) (Y 1 0 - Y 3 0 * (r^2 - 9*r + 23)) (Y 2 0 - Y 3 0 * (r - 9)) (Y 0 1 - Y 3 1 * (r^3 - 9*r^2 + 23*r - 14)) (Y 1 1 - Y 3 1 * (r^2 - 9*r + 23)) (Y 2 1 - Y 3 1 * (r - 9)) (Y 0 2 - Y 3 2 * (r^3 - 9*r^2 + 23*r - 14)) (Y 1 2 - Y 3 2 * (r^2 - 9*r + 23)) (Y 2 2 - Y 3 2 * (r - 9))), ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  have hs1 : (((d3 (Bgram a b c d).a (Bgram a b c d).b (Bgram a b c d).c (Bgram a b c d).e (Bgram a b c d).f (Bgram a b c d).h : ℤ)) : ZMod p) = pd3 (mom (a:ZMod p) b c d 0) (mom (a:ZMod p) b c d 1) (mom (a:ZMod p) b c d 2) (mom (a:ZMod p) b c d 2) (mom (a:ZMod p) b c d 3) (mom (a:ZMod p) b c d 4) := by
    simp only [Bgram, mom, d3, pd3]; push_cast; ring
  have hs2 : (((det3 (X 0 0 - X 3 0 * (r^3 - 9*r^2 + 23*r - 14)) (X 1 0 - X 3 0 * (r^2 - 9*r + 23)) (X 2 0 - X 3 0 * (r - 9)) (X 0 1 - X 3 1 * (r^3 - 9*r^2 + 23*r - 14)) (X 1 1 - X 3 1 * (r^2 - 9*r + 23)) (X 2 1 - X 3 1 * (r - 9)) (X 0 2 - X 3 2 * (r^3 - 9*r^2 + 23*r - 14)) (X 1 2 - X 3 2 * (r^2 - 9*r + 23)) (X 2 2 - X 3 2 * (r - 9)) : ℤ)) : ZMod p) = det3 (((X 0 0 : ℤ) : ZMod p) - ((X 3 0 : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p)) (((X 1 0 : ℤ) : ZMod p) - ((X 3 0 : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p)) (((X 2 0 : ℤ) : ZMod p) - ((X 3 0 : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p)) (((X 0 1 : ℤ) : ZMod p) - ((X 3 1 : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p)) (((X 1 1 : ℤ) : ZMod p) - ((X 3 1 : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p)) (((X 2 1 : ℤ) : ZMod p) - ((X 3 1 : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p)) (((X 0 2 : ℤ) : ZMod p) - ((X 3 2 : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p)) (((X 1 2 : ℤ) : ZMod p) - ((X 3 2 : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p)) (((X 2 2 : ℤ) : ZMod p) - ((X 3 2 : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p)) := by
    simp only [det3]; push_cast; ring
  have hs3 : (((det3 (Y 0 0 - Y 3 0 * (r^3 - 9*r^2 + 23*r - 14)) (Y 1 0 - Y 3 0 * (r^2 - 9*r + 23)) (Y 2 0 - Y 3 0 * (r - 9)) (Y 0 1 - Y 3 1 * (r^3 - 9*r^2 + 23*r - 14)) (Y 1 1 - Y 3 1 * (r^2 - 9*r + 23)) (Y 2 1 - Y 3 1 * (r - 9)) (Y 0 2 - Y 3 2 * (r^3 - 9*r^2 + 23*r - 14)) (Y 1 2 - Y 3 2 * (r^2 - 9*r + 23)) (Y 2 2 - Y 3 2 * (r - 9)) : ℤ)) : ZMod p) = det3 (((Y 0 0 : ℤ) : ZMod p) - ((Y 3 0 : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p)) (((Y 1 0 : ℤ) : ZMod p) - ((Y 3 0 : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p)) (((Y 2 0 : ℤ) : ZMod p) - ((Y 3 0 : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p)) (((Y 0 1 : ℤ) : ZMod p) - ((Y 3 1 : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p)) (((Y 1 1 : ℤ) : ZMod p) - ((Y 3 1 : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p)) (((Y 2 1 : ℤ) : ZMod p) - ((Y 3 1 : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p)) (((Y 0 2 : ℤ) : ZMod p) - ((Y 3 2 : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p)) (((Y 1 2 : ℤ) : ZMod p) - ((Y 3 2 : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p)) (((Y 2 2 : ℤ) : ZMod p) - ((Y 3 2 : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p)) := by
    simp only [det3]; push_cast; ring
  have hs : (((d3 (Bgram a b c d).a (Bgram a b c d).b (Bgram a b c d).c (Bgram a b c d).e (Bgram a b c d).f (Bgram a b c d).h * (det3 (X 0 0 - X 3 0 * (r^3 - 9*r^2 + 23*r - 14)) (X 1 0 - X 3 0 * (r^2 - 9*r + 23)) (X 2 0 - X 3 0 * (r - 9)) (X 0 1 - X 3 1 * (r^3 - 9*r^2 + 23*r - 14)) (X 1 1 - X 3 1 * (r^2 - 9*r + 23)) (X 2 1 - X 3 1 * (r - 9)) (X 0 2 - X 3 2 * (r^3 - 9*r^2 + 23*r - 14)) (X 1 2 - X 3 2 * (r^2 - 9*r + 23)) (X 2 2 - X 3 2 * (r - 9))) * (det3 (Y 0 0 - Y 3 0 * (r^3 - 9*r^2 + 23*r - 14)) (Y 1 0 - Y 3 0 * (r^2 - 9*r + 23)) (Y 2 0 - Y 3 0 * (r - 9)) (Y 0 1 - Y 3 1 * (r^3 - 9*r^2 + 23*r - 14)) (Y 1 1 - Y 3 1 * (r^2 - 9*r + 23)) (Y 2 1 - Y 3 1 * (r - 9)) (Y 0 2 - Y 3 2 * (r^3 - 9*r^2 + 23*r - 14)) (Y 1 2 - Y 3 2 * (r^2 - 9*r + 23)) (Y 2 2 - Y 3 2 * (r - 9))) : ℤ)) : ZMod p) = pd3 (mom (a:ZMod p) b c d 0) (mom (a:ZMod p) b c d 1) (mom (a:ZMod p) b c d 2) (mom (a:ZMod p) b c d 2) (mom (a:ZMod p) b c d 3) (mom (a:ZMod p) b c d 4) * (det3 (((X 0 0 : ℤ) : ZMod p) - ((X 3 0 : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p)) (((X 1 0 : ℤ) : ZMod p) - ((X 3 0 : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p)) (((X 2 0 : ℤ) : ZMod p) - ((X 3 0 : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p)) (((X 0 1 : ℤ) : ZMod p) - ((X 3 1 : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p)) (((X 1 1 : ℤ) : ZMod p) - ((X 3 1 : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p)) (((X 2 1 : ℤ) : ZMod p) - ((X 3 1 : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p)) (((X 0 2 : ℤ) : ZMod p) - ((X 3 2 : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p)) (((X 1 2 : ℤ) : ZMod p) - ((X 3 2 : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p)) (((X 2 2 : ℤ) : ZMod p) - ((X 3 2 : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p))) * (det3 (((Y 0 0 : ℤ) : ZMod p) - ((Y 3 0 : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p)) (((Y 1 0 : ℤ) : ZMod p) - ((Y 3 0 : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p)) (((Y 2 0 : ℤ) : ZMod p) - ((Y 3 0 : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p)) (((Y 0 1 : ℤ) : ZMod p) - ((Y 3 1 : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p)) (((Y 1 1 : ℤ) : ZMod p) - ((Y 3 1 : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p)) (((Y 2 1 : ℤ) : ZMod p) - ((Y 3 1 : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p)) (((Y 0 2 : ℤ) : ZMod p) - ((Y 3 2 : ℤ) : ZMod p) * (((r^3 - 9*r^2 + 23*r - 14) : ℤ) : ZMod p)) (((Y 1 2 : ℤ) : ZMod p) - ((Y 3 2 : ℤ) : ZMod p) * (((r^2 - 9*r + 23) : ℤ) : ZMod p)) (((Y 2 2 : ℤ) : ZMod p) - ((Y 3 2 : ℤ) : ZMod p) * (((r - 9) : ℤ) : ZMod p))) := by
    rw [Int.cast_mul, Int.cast_mul, hs1, hs2, hs3]
  rw [Int.cast_sub, Int.cast_pow, hs, Int.cast_mul, Int.cast_mul, Int.cast_neg, fin, sub_self]

end Gram
end Tetrahedral

/-! ## Starting bases whose leading minors agree modulo 4 -/
namespace Tetrahedral
open Minors Matrix

section StartPoly
variable {R : Type*} [CommRing R]

def pd4 (a b c d e f k h i j : R) : R :=
  a*(e*(h*j-i*i)-f*(f*j-k*i)+k*(f*i-k*h))
  - b*(b*(h*j-i*i)-f*(c*j-i*d)+k*(c*i-h*d))
  + c*(b*(f*j-i*k)-e*(c*j-i*d)+k*(c*k-f*d))
  - d*(b*(f*i-h*k)-e*(c*i-h*d)+f*(c*k-f*d))

def triA (a b c d e f k h i j x y z : R) : R := (quad a b c d e f k h i j x y z)

def triTwo (a b c d e f k h i j x y z y' z' : R) : R :=
  (quad a b c d e f k h i j x y z) * (e + 2*y'*f + 2*z'*k + y'^2*h + 2*y'*z'*i + z'^2*j) - ((b + x*e + y*f + z*k) + y'*(c + x*f + y*h + z*i) + z'*(d + x*k + y*i + z*j))^2

def triThree (a b c d e f k h i j x y z y' z' w : R) : R :=
  pd3 (quad a b c d e f k h i j x y z) ((b + x*e + y*f + z*k) + y'*(c + x*f + y*h + z*i) + z'*(d + x*k + y*i + z*j)) ((c + x*f + y*h + z*i) + w*(d + x*k + y*i + z*j)) (e + 2*y'*f + 2*z'*k + y'^2*h + 2*y'*z'*i + z'^2*j) ((f + y'*h + z'*i) + w*(k + y'*i + z'*j)) (h + 2*w*i + w^2*j)

end StartPoly

set_option maxRecDepth 100000 in
theorem start_parity : ∀ a b c d : ZMod 2,
    pd4 (-(mom a b c d 1)) (-(mom a b c d 2)) (-(mom a b c d 3)) (-(mom a b c d 4)) (-(mom a b c d 3)) (-(mom a b c d 4)) (-(mom a b c d 5)) (-(mom a b c d 5)) (-(mom a b c d 6)) (-(mom a b c d 7)) = 1 →
    ∃ x y z y' z' w : ZMod 2,
      triA (-(mom a b c d 1)) (-(mom a b c d 2)) (-(mom a b c d 3)) (-(mom a b c d 4)) (-(mom a b c d 3)) (-(mom a b c d 4)) (-(mom a b c d 5)) (-(mom a b c d 5)) (-(mom a b c d 6)) (-(mom a b c d 7)) x y z = 1 ∧
      triTwo (-(mom a b c d 1)) (-(mom a b c d 2)) (-(mom a b c d 3)) (-(mom a b c d 4)) (-(mom a b c d 3)) (-(mom a b c d 4)) (-(mom a b c d 5)) (-(mom a b c d 5)) (-(mom a b c d 6)) (-(mom a b c d 7)) x y z y' z' = 1 ∧
      triThree (-(mom a b c d 1)) (-(mom a b c d 2)) (-(mom a b c d 3)) (-(mom a b c d 4)) (-(mom a b c d 3)) (-(mom a b c d 4)) (-(mom a b c d 5)) (-(mom a b c d 5)) (-(mom a b c d 6)) (-(mom a b c d 7)) x y z y' z' w = 1 := by
  decide

theorem odd_of_cast (n : ℤ) (h : ((n:ℤ) : ZMod 2) = 1) : n.natAbs % 2 = 1 := by
  have h1 : ((n:ℤ) : ZMod 2) = ((1:ℤ) : ZMod 2) := by simpa using h
  have h2 := (ZMod.intCast_eq_intCast_iff' n 1 2).mp h1
  push_cast at h2
  omega

theorem cast_of_odd (n : ℤ) (h : n.natAbs % 2 = 1) : ((n:ℤ) : ZMod 2) = 1 := by
  have h2 : n % ((2:ℕ):ℤ) = 1 % ((2:ℕ):ℤ) := by
    push_cast
    omega
  have h1 := (ZMod.intCast_eq_intCast_iff' n 1 2).mpr h2
  simpa using h1

namespace Gram

/-- The three shears in one step. -/
def tri (G : Gram) (x y z y' z' w : ℤ) : Gram := ((G.step1 x y z).step2 y' z').step3 w

theorem tri_four (G : Gram) (x y z y' z' w : ℤ) : (G.tri x y z y' z' w).four = G.four := by
  simp only [tri, step3_four, step2_four, step1_four]

theorem Rep.tri {G : Gram} {M : Matrix (Fin 4) (Fin 4) ℤ} (h : Rep G M) (x y z y' z' w : ℤ) :
    Rep (G.tri x y z y' z' w) M :=
  ((h.step _ (step1_toMatrix G x y z)).step _ (step2_toMatrix _ y' z')).step _
    (step3_toMatrix _ w)

theorem red4_tri (G G' : Gram) (h : red4 G' = red4 G) (x y z y' z' w : ℤ) :
    red4 (G'.tri x y z y' z' w) = red4 (G.tri x y z y' z' w) := by
  simp only [red4, List.cons.injEq, and_true] at h
  obtain ⟨ha, hb, hc, hd, he, hf, hk, hh, hi, hj⟩ := h
  simp only [tri, red4, step1, step2, step3, quad]
  push_cast
  rw [ha, hb, hc, hd, he, hf, hk, hh, hi, hj]

theorem Rep.refl (G : Gram) : Rep G G.toMatrix := ⟨1, by simp⟩

end Gram

/-- The form of `π` in a second basis, chosen so that it agrees with the form of `-uπ`
modulo 4. -/
def Bp (a b c d : ℤ) : Gram :=
  ⟨3312*a + 17744*b + 91511*c + 461279*d, 8920*a + 47839*b + 246871*c + 1244874*d, -23265*a - 124729*b - 643526*c - 3244637*d, 44079*a + 236246*b + 1218671*c + 6143828*d,
   24023*a + 128975*b + 665982*c + 3359575*d, -62657*a - 336274*b - 1736041*c - 8756408*d, 118714*a + 636931*b + 3287620*c + 16580580*d,
   163422*a + 876759*b + 4525400*c + 22822716*d, -309629*a - 1660652*b - 8569948*c - 43215624*d, 586640*a + 3145404*b + 16229272*c + 81830277*d⟩

def Tp : Matrix (Fin 4) (Fin 4) ℤ := !![1, 3, -8, 15; 0, -1, 3, -6; -1, -3, 7, -12; -3, -8, 21, -40]

theorem Bp_toMatrix (a b c d : ℤ) :
    (Bp a b c d).toMatrix = Tpᵀ * (Bgram a b c d).toMatrix * Tp := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Gram.toMatrix, Bp, Bgram, mom, Tp, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem Bp_four (a b c d : ℤ) : (Bp a b c d).four = (Bgram a b c d).four := by
  simp only [Gram.four, Bp, Bgram, mom, d4, d3]
  ring

theorem Cgram_four (a b c d : ℤ) : (Cgram a b c d).four = (Bgram a b c d).four := by
  simp only [Gram.four, Cgram, Bgram, mom, d4, d3]
  ring

theorem Bp_red4 (a b c d : ℤ) : Gram.red4 (Bp a b c d) = Gram.red4 (Cgram a b c d) := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  simp only [Gram.red4, Bp, Cgram, mom, List.cons.injEq, and_true]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (828*(a:ZMod 4) + 4436*(b:ZMod 4) + 22878*(c:ZMod 4) + 115322*(d:ZMod 4)) * h4
  · linear_combination (2230*(a:ZMod 4) + 11960*(b:ZMod 4) + 61720*(c:ZMod 4) + 311233*(d:ZMod 4)) * h4
  · linear_combination (-5816*(a:ZMod 4) - 31180*(b:ZMod 4) - 160867*(c:ZMod 4) - 811077*(d:ZMod 4)) * h4
  · linear_combination (11022*(a:ZMod 4) + 59076*(b:ZMod 4) + 304750*(c:ZMod 4) + 1536395*(d:ZMod 4)) * h4
  · linear_combination (6006*(a:ZMod 4) + 32246*(b:ZMod 4) + 166510*(c:ZMod 4) + 839976*(d:ZMod 4)) * h4
  · linear_combination (-15662*(a:ZMod 4) - 84054*(b:ZMod 4) - 433928*(c:ZMod 4) - 2188664*(d:ZMod 4)) * h4
  · linear_combination (29693*(a:ZMod 4) + 159315*(b:ZMod 4) + 822343*(c:ZMod 4) + 4147396*(d:ZMod 4)) * h4
  · linear_combination (40870*(a:ZMod 4) + 219272*(b:ZMod 4) + 1131788*(c:ZMod 4) + 5707930*(d:ZMod 4)) * h4
  · linear_combination (-77325*(a:ZMod 4) - 414725*(b:ZMod 4) - 2140236*(c:ZMod 4) - 10792584*(d:ZMod 4)) * h4
  · linear_combination (147098*(a:ZMod 4) + 788602*(b:ZMod 4) + 4068640*(c:ZMod 4) + 20513744*(d:ZMod 4)) * h4

theorem start (a b c d : ℤ) (hodd : (Bgram a b c d).four.natAbs % 2 = 1) :
    ∃ A0 E0 : Gram, Gram.Rep A0 (Bgram a b c d).toMatrix ∧ Gram.Rep E0 (Cgram a b c d).toMatrix ∧
      A0.four = (Bgram a b c d).four ∧ E0.four = (Bgram a b c d).four ∧
      Gram.red4 A0 = Gram.red4 E0 ∧
      E0.a.natAbs % 2 = 1 ∧ E0.two.natAbs % 2 = 1 ∧ E0.three.natAbs % 2 = 1 := by
  have e : (((Cgram a b c d).four : ℤ) : ZMod 2) =
      pd4 (-(mom (a:ZMod 2) b c d 1)) (-(mom (a:ZMod 2) b c d 2)) (-(mom (a:ZMod 2) b c d 3))
        (-(mom (a:ZMod 2) b c d 4)) (-(mom (a:ZMod 2) b c d 3)) (-(mom (a:ZMod 2) b c d 4))
        (-(mom (a:ZMod 2) b c d 5)) (-(mom (a:ZMod 2) b c d 5)) (-(mom (a:ZMod 2) b c d 6))
        (-(mom (a:ZMod 2) b c d 7)) := by
    simp only [Gram.four, Cgram, mom, d4, d3, pd4]
    push_cast
    ring
  have h1 : (((Cgram a b c d).four : ℤ) : ZMod 2) = 1 :=
    cast_of_odd _ (by rw [Cgram_four]; exact hodd)
  obtain ⟨x, y, z, y', z', w, p1, p2, p3⟩ := start_parity (a:ZMod 2) b c d (e ▸ h1)
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
  obtain ⟨y', rfl⟩ := ZMod.intCast_surjective y'
  obtain ⟨z', rfl⟩ := ZMod.intCast_surjective z'
  obtain ⟨w, rfl⟩ := ZMod.intCast_surjective w
  refine ⟨(Bp a b c d).tri x y z y' z' w, (Cgram a b c d).tri x y z y' z' w,
    Gram.Rep.tri ⟨Tp, Bp_toMatrix a b c d⟩ _ _ _ _ _ _, Gram.Rep.tri (Gram.Rep.refl _) _ _ _ _ _ _,
    ?_, ?_, Gram.red4_tri _ _ (Bp_red4 a b c d) _ _ _ _ _ _, ?_, ?_, ?_⟩
  · rw [Gram.tri_four, Bp_four]
  · rw [Gram.tri_four, Cgram_four]
  · apply odd_of_cast
    rw [← p1]
    simp only [Gram.tri, Gram.step1, Gram.step2, Gram.step3, Cgram, mom, triA, quad]
    push_cast
    ring
  · apply odd_of_cast
    rw [← p2]
    simp only [Gram.two, d2, Gram.tri, Gram.step1, Gram.step2, Gram.step3, Cgram, mom, triTwo, quad]
    push_cast
    ring
  · apply odd_of_cast
    rw [← p3]
    simp only [Gram.three, d3, pd3, Gram.tri, Gram.step1, Gram.step2, Gram.step3, Cgram, mom,
      triThree, quad]
    push_cast
    ring

end Tetrahedral

/-! ## Inertia: the two forms have complementary signatures -/
namespace Tetrahedral
open Minors Jacobi Matrix

theorem inertia_le {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    {I K : Type*} [Fintype I] [Fintype K] (q : V → ℚ)
    (φ : (I → ℚ) →ₗ[ℚ] V) (ψ : (K → ℚ) →ₗ[ℚ] V) (α : I → ℚ) (β : K → ℚ)
    (hφ : ∀ y, q (φ y) = ∑ i, α i * y i ^ 2) (hψ : ∀ z, q (ψ z) = ∑ k, β k * z k ^ 2) :
    Nat.card {i // α i < 0} + Nat.card {k // 0 < β k} ≤ Module.finrank ℚ V := by
  classical
  let eS : ({i // α i < 0} → ℚ) →ₗ[ℚ] (I → ℚ) :=
    { toFun := fun y i => if h : α i < 0 then y ⟨i, h⟩ else 0
      map_add' := by
        intro y z
        funext i
        by_cases h : α i < 0 <;> simp [h]
      map_smul' := by
        intro c y
        funext i
        by_cases h : α i < 0 <;> simp [h] }
  let eP : ({k // 0 < β k} → ℚ) →ₗ[ℚ] (K → ℚ) :=
    { toFun := fun z k => if h : 0 < β k then z ⟨k, h⟩ else 0
      map_add' := by
        intro y z
        funext k
        by_cases h : 0 < β k <;> simp [h]
      map_smul' := by
        intro c y
        funext k
        by_cases h : 0 < β k <;> simp [h] }
  have hSs : ∀ (y : {i // α i < 0} → ℚ) (s : {i // α i < 0}), eS y s.1 = y s :=
    fun y s => by
      show (if h : α s.1 < 0 then y ⟨s.1, h⟩ else 0) = y s
      simp [s.2]
  have hPs : ∀ (z : {k // 0 < β k} → ℚ) (s : {k // 0 < β k}), eP z s.1 = z s :=
    fun z s => by
      show (if h : 0 < β s.1 then z ⟨s.1, h⟩ else 0) = z s
      simp [s.2]
  have hS0 : ∀ (y : {i // α i < 0} → ℚ) (i : I), ¬ α i < 0 → eS y i = 0 :=
    fun y i h => by
      show (if h' : α i < 0 then y ⟨i, h'⟩ else 0) = 0
      simp [h]
  have hP0 : ∀ (z : {k // 0 < β k} → ℚ) (k : K), ¬ 0 < β k → eP z k = 0 :=
    fun z k h => by
      show (if h' : 0 < β k then z ⟨k, h'⟩ else 0) = 0
      simp [h]
  have hS : ∀ (y : {i // α i < 0} → ℚ) (i : I), α i * eS y i ^ 2 ≤ 0 := by
    intro y i
    by_cases h : α i < 0
    · exact mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg _)
    · rw [hS0 y i h]
      simp
  have hP : ∀ (z : {k // 0 < β k} → ℚ) (k : K), 0 ≤ β k * eP z k ^ 2 := by
    intro z k
    by_cases h : 0 < β k
    · exact mul_nonneg h.le (sq_nonneg _)
    · rw [hP0 z k h]
      simp
  let L : (({i // α i < 0} → ℚ) × ({k // 0 < β k} → ℚ)) →ₗ[ℚ] V :=
    LinearMap.coprod (φ ∘ₗ eS) (-(ψ ∘ₗ eP))
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, z⟩ h
    have h' : φ (eS y) + -(ψ (eP z)) = 0 := h
    have h1 : φ (eS y) = ψ (eP z) := add_neg_eq_zero.mp h'
    have sum_eq : ∑ i, α i * eS y i ^ 2 = ∑ k, β k * eP z k ^ 2 := by
      rw [← hφ, ← hψ, h1]
    have hle : ∑ i, α i * eS y i ^ 2 ≤ 0 := Finset.sum_nonpos (fun i _ => hS y i)
    have hge : 0 ≤ ∑ k, β k * eP z k ^ 2 := Finset.sum_nonneg (fun k _ => hP z k)
    have z1 : ∑ i, α i * eS y i ^ 2 = 0 := le_antisymm hle (sum_eq ▸ hge)
    have z2 : ∑ k, β k * eP z k ^ 2 = 0 := sum_eq.symm.trans z1
    have y0 : y = 0 := by
      funext s
      have h3 := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hS y i)).mp z1 s.1 (Finset.mem_univ _)
      rw [hSs] at h3
      rcases mul_eq_zero.mp h3 with h0 | h0
      · exact absurd h0 (ne_of_lt s.2)
      · simpa using h0
    have z0 : z = 0 := by
      funext s
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hP z k)).mp z2 s.1 (Finset.mem_univ _)
      rw [hPs] at h3
      rcases mul_eq_zero.mp h3 with h0 | h0
      · exact absurd h0 (ne_of_gt s.2)
      · simpa using h0
    rw [y0, z0]
    rfl
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Nat.card_eq_fintype_card, Module.finrank_prod, Module.finrank_fintype_fun_eq_card] using h

theorem card16 (p : Fin 4 → Prop) [DecidablePred p] :
    Nat.card {x : Fin 4 × Fin 4 // p x.1} =
      4 * ((if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0)
        + (if p 3 then 1 else 0)) := by
  rw [Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := p)), Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fin.sum_univ_four, Fintype.card_fin]
  ring

theorem inertia16 {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (hV : Module.finrank ℚ V = 16) (q : V → ℚ)
    (φ ψ : (Fin 4 × Fin 4 → ℚ) →ₗ[ℚ] V) (α β : Fin 4 → ℚ)
    (hφ : ∀ y, q (φ y) = ∑ x : Fin 4 × Fin 4, α x.1 * y x ^ 2)
    (hψ : ∀ y, q (ψ y) = ∑ x : Fin 4 × Fin 4, β x.1 * y x ^ 2) :
    4 * ((if α 0 < 0 then 1 else 0) + (if α 1 < 0 then 1 else 0) + (if α 2 < 0 then 1 else 0)
        + (if α 3 < 0 then 1 else 0))
      + 4 * ((if 0 < β 0 then 1 else 0) + (if 0 < β 1 then 1 else 0) + (if 0 < β 2 then 1 else 0)
        + (if 0 < β 3 then 1 else 0)) ≤ 16 := by
  have h : Nat.card {x : Fin 4 × Fin 4 // α x.1 < 0} + Nat.card {x : Fin 4 × Fin 4 // 0 < β x.1}
      ≤ Module.finrank ℚ V :=
    inertia_le q φ ψ (fun x => α x.1) (fun x => β x.1) hφ hψ
  have h1 : Nat.card {x : Fin 4 × Fin 4 // α x.1 < 0} =
      4 * ((if α 0 < 0 then 1 else 0) + (if α 1 < 0 then 1 else 0) + (if α 2 < 0 then 1 else 0)
        + (if α 3 < 0 then 1 else 0)) := card16 (fun j => α j < 0)
  have h2 : Nat.card {x : Fin 4 × Fin 4 // 0 < β x.1} =
      4 * ((if 0 < β 0 then 1 else 0) + (if 0 < β 1 then 1 else 0) + (if 0 < β 2 then 1 else 0)
        + (if 0 < β 3 then 1 else 0)) := card16 (fun j => 0 < β j)
  rw [h1, h2, hV] at h
  exact h

theorem flip (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (decide (a < 0) != decide (b < 0)).toNat = if a * b < 0 then 1 else 0 := by
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · have h3 : ¬ a * b < 0 := not_lt.mpr (mul_pos_of_neg_of_neg h1 h2).le
    simp [h1, h2, h3]
  · have h3 : a * b < 0 := mul_neg_of_neg_of_pos h1 h2
    have h4 : ¬ b < 0 := not_lt.mpr h2.le
    simp [h1, h3, h4]
  · have h3 : a * b < 0 := mul_neg_of_pos_of_neg h1 h2
    have h4 : ¬ a < 0 := not_lt.mpr h1.le
    simp [h2, h3, h4]
  · have h3 : ¬ a * b < 0 := not_lt.mpr (mul_pos h1 h2).le
    have h4 : ¬ a < 0 := not_lt.mpr h1.le
    have h5 : ¬ b < 0 := not_lt.mpr h2.le
    simp [h3, h4, h5]

theorem index_eq (a b c d : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    negCount a b c d = (if a < 0 then 1 else 0) + (if a * b < 0 then 1 else 0)
      + (if b * c < 0 then 1 else 0) + (if c * d < 0 then 1 else 0) := by
  unfold negCount changes
  rw [flip a b ha hb, flip b c hb hc, flip c d hc hd]
  by_cases h : a < 0 <;> simp [h]

theorem posneg (n : ℤ) (h : n ≠ 0) :
    (if 0 < n then 1 else 0 : ℕ) + (if n < 0 then 1 else 0) = 1 := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · simp [h1, not_lt.mpr h1.le]
  · have h2 : ¬ n < 0 := not_lt.mpr h1.le
    have h3 : 0 < n := h1
    simp [h2, h3]

theorem count_final (t1 t2 t3 t4 s1 s2 s3 s4 p1 p2 p3 p4 r1 r2 r3 r4 : ℕ)
    (hp1 : p1 + t1 = 1) (hp2 : p2 + t2 = 1) (hp3 : p3 + t3 = 1) (hp4 : p4 + t4 = 1)
    (hr1 : r1 + s1 = 1) (hr2 : r2 + s2 = 1) (hr3 : r3 + s3 = 1) (hr4 : r4 + s4 = 1)
    (I1 : 4 * (t1 + t2 + t3 + t4) + 4 * (s1 + s2 + s3 + s4) ≤ 16)
    (I2 : 4 * (r1 + r2 + r3 + r4) + 4 * (p1 + p2 + p3 + p4) ≤ 16) :
    t1 + t2 + t3 + t4 + (s1 + s2 + s3 + s4) = 4 := by
  omega

theorem cA (n : ℤ) : (if ((n:ℤ):ℚ) < 0 then 1 else 0 : ℕ) = if n < 0 then 1 else 0 := by simp
theorem cB (n : ℤ) : (if (0:ℚ) < -((n:ℤ):ℚ) then 1 else 0 : ℕ) = if n < 0 then 1 else 0 := by simp
theorem cC (n : ℤ) : (if -((n:ℤ):ℚ) < 0 then 1 else 0 : ℕ) = if 0 < n then 1 else 0 := by simp
theorem cD (n : ℤ) : (if (0:ℚ) < ((n:ℤ):ℚ) then 1 else 0 : ℕ) = if 0 < n then 1 else 0 := by simp

namespace Gram

theorem rep_bil (G M : Gram) (X : Matrix (Fin 4) (Fin 4) ℤ)
    (h : G.toMatrix = Xᵀ * M.toMatrix * X) (w0 w1 w2 w3 v0 v1 v2 v3 : ℤ) :
    bil M.a M.b M.c M.d M.e M.f M.k M.h M.i M.j
      (X 0 0 * w0 + X 0 1 * w1 + X 0 2 * w2 + X 0 3 * w3) (X 1 0 * w0 + X 1 1 * w1 + X 1 2 * w2 + X 1 3 * w3) (X 2 0 * w0 + X 2 1 * w1 + X 2 2 * w2 + X 2 3 * w3) (X 3 0 * w0 + X 3 1 * w1 + X 3 2 * w2 + X 3 3 * w3)
      (X 0 0 * v0 + X 0 1 * v1 + X 0 2 * v2 + X 0 3 * v3) (X 1 0 * v0 + X 1 1 * v1 + X 1 2 * v2 + X 1 3 * v3) (X 2 0 * v0 + X 2 1 * v1 + X 2 2 * v2 + X 2 3 * v3) (X 3 0 * v0 + X 3 1 * v1 + X 3 2 * v2 + X 3 3 * v3) =
    bil G.a G.b G.c G.d G.e G.f G.k G.h G.i G.j w0 w1 w2 w3 v0 v1 v2 v3 := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e02 := congrFun (congrFun h 0) 2
  have e03 := congrFun (congrFun h 0) 3
  have e11 := congrFun (congrFun h 1) 1
  have e12 := congrFun (congrFun h 1) 2
  have e13 := congrFun (congrFun h 1) 3
  have e22 := congrFun (congrFun h 2) 2
  have e23 := congrFun (congrFun h 2) 3
  have e33 := congrFun (congrFun h 3) 3
  simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_four] at e00 e01 e02 e03 e11 e12 e13 e22 e23 e33
  simp only [bil]
  linear_combination (-(w0*v0)) * e00 + (-(w0*v1 + w1*v0)) * e01 + (-(w0*v2 + w2*v0)) * e02 + (-(w0*v3 + w3*v0)) * e03 + (-(w1*v1)) * e11 + (-(w1*v2 + w2*v1)) * e12 + (-(w1*v3 + w3*v1)) * e13 + (-(w2*v2)) * e22 + (-(w2*v3 + w3*v2)) * e23 + (-(w3*v3)) * e33

end Gram

section Algebra
variable {H : Type*} [CommRing H] [Algebra ℚ H]

theorem lam_int (lam : H →ₗ[ℚ] ℚ) (n : ℤ) (x : H) : lam ((n:H) * x) = (n:ℚ) * lam x := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

/-- The element `x0 + x1 u + x2 u² + x3 u³`. -/
def xi (u : H) (x0 x1 x2 x3 : ℤ) : H := (x0:H) + (x1:H) * u + (x2:H) * u^2 + (x3:H) * u^3

theorem lam_bil_gen (lam : H →ₗ[ℚ] ℚ) (ρ u : H) (m0 m1 m2 m3 m4 m5 m6 : ℤ)
    (h0 : lam ρ = (m0:ℚ)) (h1 : lam (ρ * u) = (m1:ℚ)) (h2 : lam (ρ * u^2) = (m2:ℚ))
    (h3 : lam (ρ * u^3) = (m3:ℚ)) (h4 : lam (ρ * u^4) = (m4:ℚ)) (h5 : lam (ρ * u^5) = (m5:ℚ))
    (h6 : lam (ρ * u^6) = (m6:ℚ)) (x0 x1 x2 x3 y0 y1 y2 y3 : ℤ) :
    lam (ρ * xi u x0 x1 x2 x3 * xi u y0 y1 y2 y3) =
      ((bil m0 m1 m2 m3 m2 m3 m4 m4 m5 m6 x0 x1 x2 x3 y0 y1 y2 y3 : ℤ) : ℚ) := by
  have e : ρ * xi u x0 x1 x2 x3 * xi u y0 y1 y2 y3 = (((x0*y0 : ℤ)) : H) * (ρ) + (((x0*y1 + x1*y0 : ℤ)) : H) * (ρ * u) + (((x0*y2 + x1*y1 + x2*y0 : ℤ)) : H) * (ρ * u^2) + (((x0*y3 + x1*y2 + x2*y1 + x3*y0 : ℤ)) : H) * (ρ * u^3) + (((x1*y3 + x2*y2 + x3*y1 : ℤ)) : H) * (ρ * u^4) + (((x2*y3 + x3*y2 : ℤ)) : H) * (ρ * u^5) + (((x3*y3 : ℤ)) : H) * (ρ * u^6) := by
    simp only [xi]
    push_cast
    ring
  rw [e]
  simp only [map_add, lam_int, h0, h1, h2, h3, h4, h5, h6]
  simp only [bil]
  push_cast
  ring

/-- The element of `H` with coordinate vector `X w`. -/
def xv (u : H) (X : Matrix (Fin 4) (Fin 4) ℤ) (w0 w1 w2 w3 : ℤ) : H :=
  xi u (X 0 0 * w0 + X 0 1 * w1 + X 0 2 * w2 + X 0 3 * w3) (X 1 0 * w0 + X 1 1 * w1 + X 1 2 * w2 + X 1 3 * w3) (X 2 0 * w0 + X 2 1 * w1 + X 2 2 * w2 + X 2 3 * w3) (X 3 0 * w0 + X 3 1 * w1 + X 3 2 * w2 + X 3 3 * w3)

theorem diagH (lam : H →ₗ[ℚ] ℚ) (ρ u : H) (m0 m1 m2 m3 m4 m5 m6 : ℤ)
    (h0 : lam ρ = (m0:ℚ)) (h1 : lam (ρ * u) = (m1:ℚ)) (h2 : lam (ρ * u^2) = (m2:ℚ))
    (h3 : lam (ρ * u^3) = (m3:ℚ)) (h4 : lam (ρ * u^4) = (m4:ℚ)) (h5 : lam (ρ * u^5) = (m5:ℚ))
    (h6 : lam (ρ * u^6) = (m6:ℚ)) (G : Gram) (X : Matrix (Fin 4) (Fin 4) ℤ)
    (hX : G.toMatrix = Xᵀ * (Gram.mk m0 m1 m2 m3 m2 m3 m4 m4 m5 m6).toMatrix * X) :
    ∃ e0 e1 e2 e3 : H,
      lam (ρ * e0 * e0) = ((G.a : ℤ) : ℚ) ∧
      lam (ρ * e0 * e1) = 0 ∧
      lam (ρ * e0 * e2) = 0 ∧
      lam (ρ * e0 * e3) = 0 ∧
      lam (ρ * e1 * e1) = ((G.a * G.two : ℤ) : ℚ) ∧
      lam (ρ * e1 * e2) = 0 ∧
      lam (ρ * e1 * e3) = 0 ∧
      lam (ρ * e2 * e2) = ((G.two * G.three : ℤ) : ℚ) ∧
      lam (ρ * e2 * e3) = 0 ∧
      lam (ρ * e3 * e3) = ((G.three * G.four : ℤ) : ℚ) := by
  have key : ∀ w0 w1 w2 w3 v0 v1 v2 v3 : ℤ,
      lam (ρ * xv u X w0 w1 w2 w3 * xv u X v0 v1 v2 v3) =
        ((bil G.a G.b G.c G.d G.e G.f G.k G.h G.i G.j w0 w1 w2 w3 v0 v1 v2 v3 : ℤ) : ℚ) := by
    intro w0 w1 w2 w3 v0 v1 v2 v3
    simp only [xv]
    rw [lam_bil_gen lam ρ u m0 m1 m2 m3 m4 m5 m6 h0 h1 h2 h3 h4 h5 h6]
    exact congrArg _ (Gram.rep_bil G _ X hX w0 w1 w2 w3 v0 v1 v2 v3)
  refine ⟨xv u X 1 0 0 0, xv u X (-G.b) G.a 0 0,
    xv u X (G.b*G.f - G.c*G.e) (G.b*G.c - G.a*G.f) (G.a*G.e - G.b^2) 0,
    xv u X (-G.b*G.f*G.i + G.b*G.h*G.k + G.c*G.e*G.i - G.c*G.f*G.k - G.d*G.e*G.h + G.d*G.f^2) (G.a*G.f*G.i - G.a*G.h*G.k - G.b*G.c*G.i + G.b*G.d*G.h + G.c^2*G.k - G.c*G.d*G.f) (-G.a*G.e*G.i + G.a*G.f*G.k + G.b^2*G.i - G.b*G.c*G.k - G.b*G.d*G.f + G.c*G.d*G.e) (G.a*G.e*G.h - G.a*G.f^2 - G.b^2*G.h + 2*G.b*G.c*G.f - G.c^2*G.e),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [key]
    simp only [bil, Gram.two, Gram.three, Gram.four, d2, d3, d4]
    push_cast
    ring

theorem diag16 (lam : H →ₗ[ℚ] ℚ) (ρ e0 e1 e2 e3 : H) (α : Fin 4 → ℚ)
    (h00 : lam (ρ * e0 * e0) = α 0) (h01 : lam (ρ * e0 * e1) = 0) (h02 : lam (ρ * e0 * e2) = 0)
    (h03 : lam (ρ * e0 * e3) = 0) (h11 : lam (ρ * e1 * e1) = α 1) (h12 : lam (ρ * e1 * e2) = 0)
    (h13 : lam (ρ * e1 * e3) = 0) (h22 : lam (ρ * e2 * e2) = α 2) (h23 : lam (ρ * e2 * e3) = 0)
    (h33 : lam (ρ * e3 * e3) = α 3) :
    ∃ φ : (Fin 4 × Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → H),
      ∀ y, (∑ i, lam (ρ * φ y i * φ y i)) = ∑ x : Fin 4 × Fin 4, α x.1 * y x ^ 2 := by
  let pr : Fin 4 × Fin 4 → ((Fin 4 × Fin 4 → ℚ) →ₗ[ℚ] ℚ) := fun x => LinearMap.proj x
  let φ : (Fin 4 × Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → H) :=
    LinearMap.pi (fun i => LinearMap.smulRight (pr (0, i)) e0 + LinearMap.smulRight (pr (1, i)) e1
      + LinearMap.smulRight (pr (2, i)) e2 + LinearMap.smulRight (pr (3, i)) e3)
  refine ⟨φ, ?_⟩
  intro y
  have key : ∀ y0 y1 y2 y3 : ℚ,
      lam (ρ * (y0 • e0 + y1 • e1 + y2 • e2 + y3 • e3) * (y0 • e0 + y1 • e1 + y2 • e2 + y3 • e3)) =
        α 0 * y0^2 + α 1 * y1^2 + α 2 * y2^2 + α 3 * y3^2 := by
    intro y0 y1 y2 y3
    have e : ρ * (y0 • e0 + y1 • e1 + y2 • e2 + y3 • e3) * (y0 • e0 + y1 • e1 + y2 • e2 + y3 • e3) =
        (y0 * y0) • (ρ * e0 * e0) + (y0 * y1) • (ρ * e0 * e1) + (y0 * y2) • (ρ * e0 * e2) + (y0 * y3) • (ρ * e0 * e3) + (y1 * y0) • (ρ * e0 * e1) + (y1 * y1) • (ρ * e1 * e1) + (y1 * y2) • (ρ * e1 * e2) + (y1 * y3) • (ρ * e1 * e3) + (y2 * y0) • (ρ * e0 * e2) + (y2 * y1) • (ρ * e1 * e2) + (y2 * y2) • (ρ * e2 * e2) + (y2 * y3) • (ρ * e2 * e3) + (y3 * y0) • (ρ * e0 * e3) + (y3 * y1) • (ρ * e1 * e3) + (y3 * y2) • (ρ * e2 * e3) + (y3 * y3) • (ρ * e3 * e3) := by
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [e]
    simp only [map_add, map_smul, smul_eq_mul, h00, h01, h02, h03, h11, h12, h13, h22, h23, h33]
    ring
  have hφ : ∀ i, φ y i = y (0, i) • e0 + y (1, i) • e1 + y (2, i) • e2 + y (3, i) • e3 :=
    fun i => rfl
  rw [Fin.sum_univ_four, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four]
  rw [hφ 0, hφ 1, hφ 2, hφ 3, key, key, key, key]
  ring

theorem inertia_abs [Module.Finite ℚ H] (hH : Module.finrank ℚ H = 4) (u w : H)
    (hu : u^4 - 9*u^3 + 23*u^2 - 14*u + 1 = 0) (hw : w * (9*u^2 + 14) = 1)
    (lam : H →ₗ[ℚ] ℚ) (s0 : lam 1 = 0) (s1 : lam u = 0) (s2 : lam (u^2) = 0)
    (s3 : lam (u^3) = 1) (a b c d : ℤ) (A E : Gram)
    (hA : A.Rep (Bgram a b c d).toMatrix) (hE : E.Rep (Cgram a b c d).toMatrix)
    (nA1 : A.a ≠ 0) (nA2 : A.two ≠ 0) (nA3 : A.three ≠ 0) (nA4 : A.four ≠ 0)
    (nE1 : E.a ≠ 0) (nE2 : E.two ≠ 0) (nE3 : E.three ≠ 0) (nE4 : E.four ≠ 0) :
    A.index + E.index = 4 := by
  have s4 : lam (u^4) = 9 := by
    have e : u^4 = ((9:ℤ):H) * u^3 + ((-23:ℤ):H) * u^2 + ((14:ℤ):H) * u + ((-1:ℤ):H) * 1 := by
      push_cast
      linear_combination 1 * hu
    rw [e]
    simp only [map_add, lam_int, s3, s2, s1, s0]
    norm_num
  have s5 : lam (u^5) = 58 := by
    have e : u^5 = ((9:ℤ):H) * u^4 + ((-23:ℤ):H) * u^3 + ((14:ℤ):H) * u^2 + ((-1:ℤ):H) * u := by
      push_cast
      linear_combination u * hu
    rw [e]
    simp only [map_add, lam_int, s4, s3, s2, s1]
    norm_num
  have s6 : lam (u^6) = 329 := by
    have e : u^6 = ((9:ℤ):H) * u^5 + ((-23:ℤ):H) * u^4 + ((14:ℤ):H) * u^3 + ((-1:ℤ):H) * u^2 := by
      push_cast
      linear_combination u^2 * hu
    rw [e]
    simp only [map_add, lam_int, s5, s4, s3, s2]
    norm_num
  have s7 : lam (u^7) = 1752 := by
    have e : u^7 = ((9:ℤ):H) * u^6 + ((-23:ℤ):H) * u^5 + ((14:ℤ):H) * u^4 + ((-1:ℤ):H) * u^3 := by
      push_cast
      linear_combination u^3 * hu
    rw [e]
    simp only [map_add, lam_int, s6, s5, s4, s3]
    norm_num
  have s8 : lam (u^8) = 9004 := by
    have e : u^8 = ((9:ℤ):H) * u^7 + ((-23:ℤ):H) * u^6 + ((14:ℤ):H) * u^5 + ((-1:ℤ):H) * u^4 := by
      push_cast
      linear_combination u^4 * hu
    rw [e]
    simp only [map_add, lam_int, s7, s6, s5, s4]
    norm_num
  have s9 : lam (u^9) = 45288 := by
    have e : u^9 = ((9:ℤ):H) * u^8 + ((-23:ℤ):H) * u^7 + ((14:ℤ):H) * u^6 + ((-1:ℤ):H) * u^5 := by
      push_cast
      linear_combination u^5 * hu
    rw [e]
    simp only [map_add, lam_int, s8, s7, s6, s5]
    norm_num
  have s10 : lam (u^10) = 224699 := by
    have e : u^10 = ((9:ℤ):H) * u^9 + ((-23:ℤ):H) * u^8 + ((14:ℤ):H) * u^7 + ((-1:ℤ):H) * u^6 := by
      push_cast
      linear_combination u^6 * hu
    rw [e]
    simp only [map_add, lam_int, s9, s8, s7, s6]
    norm_num
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : H, ϖ = ((a:ℤ):H) + ((b:ℤ):H) * u + ((c:ℤ):H) * u^2 + ((d:ℤ):H) * u^3 :=
    ⟨_, rfl⟩
  have t0 : lam (ϖ) = ((mom a b c d 0 : ℤ) : ℚ) := by
    have e : ϖ = ((a:ℤ):H) * 1 + ((b:ℤ):H) * u + ((c:ℤ):H) * u^2 + ((d:ℤ):H) * u^3 := by
      rw [hϖ]
      ring
    rw [e]
    simp only [map_add, lam_int, s0, s1, s2, s3]
    simp only [mom]
    ring
  have t1 : lam (ϖ * u) = ((mom a b c d 1 : ℤ) : ℚ) := by
    have e : ϖ * u = ((a:ℤ):H) * u + ((b:ℤ):H) * u^2 + ((c:ℤ):H) * u^3 + ((d:ℤ):H) * u^4 := by
      rw [hϖ]
      ring
    rw [e]
    simp only [map_add, lam_int, s1, s2, s3, s4]
    simp only [mom]
    push_cast
    ring
  have t2 : lam (ϖ * u^2) = ((mom a b c d 2 : ℤ) : ℚ) := by
    have e : ϖ * u^2 = ((a:ℤ):H) * u^2 + ((b:ℤ):H) * u^3 + ((c:ℤ):H) * u^4 + ((d:ℤ):H) * u^5 := by
      rw [hϖ]
      ring
    rw [e]
    simp only [map_add, lam_int, s2, s3, s4, s5]
    simp only [mom]
    push_cast
    ring
  have t3 : lam (ϖ * u^3) = ((mom a b c d 3 : ℤ) : ℚ) := by
    have e : ϖ * u^3 = ((a:ℤ):H) * u^3 + ((b:ℤ):H) * u^4 + ((c:ℤ):H) * u^5 + ((d:ℤ):H) * u^6 := by
      rw [hϖ]
      ring
    rw [e]
    simp only [map_add, lam_int, s3, s4, s5, s6]
    simp only [mom]
    push_cast
    ring
  have t4 : lam (ϖ * u^4) = ((mom a b c d 4 : ℤ) : ℚ) := by
    have e : ϖ * u^4 = ((a:ℤ):H) * u^4 + ((b:ℤ):H) * u^5 + ((c:ℤ):H) * u^6 + ((d:ℤ):H) * u^7 := by
      rw [hϖ]
      ring
    rw [e]
    simp only [map_add, lam_int, s4, s5, s6, s7]
    simp only [mom]
    push_cast
    ring
  have t5 : lam (ϖ * u^5) = ((mom a b c d 5 : ℤ) : ℚ) := by
    have e : ϖ * u^5 = ((a:ℤ):H) * u^5 + ((b:ℤ):H) * u^6 + ((c:ℤ):H) * u^7 + ((d:ℤ):H) * u^8 := by
      rw [hϖ]
      ring
    rw [e]
    simp only [map_add, lam_int, s5, s6, s7, s8]
    simp only [mom]
    push_cast
    ring
  have t6 : lam (ϖ * u^6) = ((mom a b c d 6 : ℤ) : ℚ) := by
    have e : ϖ * u^6 = ((a:ℤ):H) * u^6 + ((b:ℤ):H) * u^7 + ((c:ℤ):H) * u^8 + ((d:ℤ):H) * u^9 := by
      rw [hϖ]
      ring
    rw [e]
    simp only [map_add, lam_int, s6, s7, s8, s9]
    simp only [mom]
    push_cast
    ring
  have t7 : lam (ϖ * u^7) = ((mom a b c d 7 : ℤ) : ℚ) := by
    have e : ϖ * u^7 = ((a:ℤ):H) * u^7 + ((b:ℤ):H) * u^8 + ((c:ℤ):H) * u^9 + ((d:ℤ):H) * u^10 := by
      rw [hϖ]
      ring
    rw [e]
    simp only [map_add, lam_int, s7, s8, s9, s10]
    simp only [mom]
    push_cast
    ring
  have c0 : lam ((-u * ϖ)) = ((-mom a b c d 1 : ℤ) : ℚ) := by
    have e : (-u * ϖ) = ((-1:ℤ):H) * (ϖ * u) := by
      push_cast
      ring
    rw [e, lam_int, t1]
    push_cast
    ring
  have c1 : lam ((-u * ϖ) * u) = ((-mom a b c d 2 : ℤ) : ℚ) := by
    have e : (-u * ϖ) * u = ((-1:ℤ):H) * (ϖ * u^2) := by
      push_cast
      ring
    rw [e, lam_int, t2]
    push_cast
    ring
  have c2 : lam ((-u * ϖ) * u^2) = ((-mom a b c d 3 : ℤ) : ℚ) := by
    have e : (-u * ϖ) * u^2 = ((-1:ℤ):H) * (ϖ * u^3) := by
      push_cast
      ring
    rw [e, lam_int, t3]
    push_cast
    ring
  have c3 : lam ((-u * ϖ) * u^3) = ((-mom a b c d 4 : ℤ) : ℚ) := by
    have e : (-u * ϖ) * u^3 = ((-1:ℤ):H) * (ϖ * u^4) := by
      push_cast
      ring
    rw [e, lam_int, t4]
    push_cast
    ring
  have c4 : lam ((-u * ϖ) * u^4) = ((-mom a b c d 5 : ℤ) : ℚ) := by
    have e : (-u * ϖ) * u^4 = ((-1:ℤ):H) * (ϖ * u^5) := by
      push_cast
      ring
    rw [e, lam_int, t5]
    push_cast
    ring
  have c5 : lam ((-u * ϖ) * u^5) = ((-mom a b c d 6 : ℤ) : ℚ) := by
    have e : (-u * ϖ) * u^5 = ((-1:ℤ):H) * (ϖ * u^6) := by
      push_cast
      ring
    rw [e, lam_int, t6]
    push_cast
    ring
  have c6 : lam ((-u * ϖ) * u^6) = ((-mom a b c d 7 : ℤ) : ℚ) := by
    have e : (-u * ϖ) * u^6 = ((-1:ℤ):H) * (ϖ * u^7) := by
      push_cast
      ring
    rw [e, lam_int, t7]
    push_cast
    ring
  obtain ⟨X, hX⟩ := hA
  obtain ⟨Y, hY⟩ := hE
  obtain ⟨e0, e1, e2, e3, a00, a01, a02, a03, a11, a12, a13, a22, a23, a33⟩ :=
    diagH lam ϖ u _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5 t6 A X hX
  obtain ⟨f0, f1, f2, f3, b00, b01, b02, b03, b11, b12, b13, b22, b23, b33⟩ :=
    diagH lam (-u * ϖ) u _ _ _ _ _ _ _ c0 c1 c2 c3 c4 c5 c6 E Y hY
  obtain ⟨φ, hφ⟩ := diag16 lam ϖ e0 e1 e2 e3 ![((A.a : ℤ) : ℚ), ((A.a * A.two : ℤ) : ℚ), ((A.two * A.three : ℤ) : ℚ), ((A.three * A.four : ℤ) : ℚ)]
    a00 a01 a02 a03 a11 a12 a13 a22 a23 a33
  obtain ⟨φ', hφ'⟩ := diag16 lam (-u * ϖ) f0 f1 f2 f3 ![((E.a : ℤ) : ℚ), ((E.a * E.two : ℤ) : ℚ), ((E.two * E.three : ℤ) : ℚ), ((E.three * E.four : ℤ) : ℚ)]
    b00 b01 b02 b03 b11 b12 b13 b22 b23 b33
  let T : (Fin 4 → H) →ₗ[ℚ] (Fin 4 → H) :=
    LinearMap.pi ![(LinearMap.mulLeft ℚ (w * (3*u^3 - 18*u))) ∘ₗ (LinearMap.proj 0 : (Fin 4 → H) →ₗ[ℚ] H) + (LinearMap.mulLeft ℚ (w * (3 - 18*u^2))) ∘ₗ (LinearMap.proj 1 : (Fin 4 → H) →ₗ[ℚ] H) + (LinearMap.mulLeft ℚ (w * (-2*u^2 + 5*u + 2))) ∘ₗ (LinearMap.proj 2 : (Fin 4 → H) →ₗ[ℚ] H) + (LinearMap.mulLeft ℚ (w * (-u^2 - 10*u + 1))) ∘ₗ (LinearMap.proj 3 : (Fin 4 → H) →ₗ[ℚ] H),
      (LinearMap.mulLeft ℚ (w * (18*u^2 - 3))) ∘ₗ (LinearMap.proj 0 : (Fin 4 → H) →ₗ[ℚ] H) + (LinearMap.mulLeft ℚ (w * (3*u^3 - 18*u))) ∘ₗ (LinearMap.proj 1 : (Fin 4 → H) →ₗ[ℚ] H) + (LinearMap.mulLeft ℚ (w * (-u^2 - 10*u + 1))) ∘ₗ (LinearMap.proj 2 : (Fin 4 → H) →ₗ[ℚ] H) + (LinearMap.mulLeft ℚ (w * (2*u^2 - 5*u - 2))) ∘ₗ (LinearMap.proj 3 : (Fin 4 → H) →ₗ[ℚ] H),
      (LinearMap.mulLeft ℚ (w * (2*u^2 - 5*u - 2))) ∘ₗ (LinearMap.proj 0 : (Fin 4 → H) →ₗ[ℚ] H) + (LinearMap.mulLeft ℚ (w * (u^2 + 10*u - 1))) ∘ₗ (LinearMap.proj 1 : (Fin 4 → H) →ₗ[ℚ] H) + (LinearMap.mulLeft ℚ (w * (3*u^3 - 18*u))) ∘ₗ (LinearMap.proj 2 : (Fin 4 → H) →ₗ[ℚ] H) + (LinearMap.mulLeft ℚ (w * (3 - 18*u^2))) ∘ₗ (LinearMap.proj 3 : (Fin 4 → H) →ₗ[ℚ] H),
      (LinearMap.mulLeft ℚ (w * (u^2 + 10*u - 1))) ∘ₗ (LinearMap.proj 0 : (Fin 4 → H) →ₗ[ℚ] H) + (LinearMap.mulLeft ℚ (w * (-2*u^2 + 5*u + 2))) ∘ₗ (LinearMap.proj 1 : (Fin 4 → H) →ₗ[ℚ] H) + (LinearMap.mulLeft ℚ (w * (18*u^2 - 3))) ∘ₗ (LinearMap.proj 2 : (Fin 4 → H) →ₗ[ℚ] H) + (LinearMap.mulLeft ℚ (w * (3*u^3 - 18*u))) ∘ₗ (LinearMap.proj 3 : (Fin 4 → H) →ₗ[ℚ] H)]
  have hN : (u^2 - 1)^2 + (5*u)^2 = u * (9*u^2 + 14) := by linear_combination hu
  have hT : ∀ x : Fin 4 → H, ∑ i, T x i * T x i = u * ∑ i, x i * x i := by
    intro x
    have r0 : T x 0 = w * (3*u^3 - 18*u) * x 0 + w * (3 - 18*u^2) * x 1 + w * (-2*u^2 + 5*u + 2) * x 2 + w * (-u^2 - 10*u + 1) * x 3 := rfl
    have r1 : T x 1 = w * (18*u^2 - 3) * x 0 + w * (3*u^3 - 18*u) * x 1 + w * (-u^2 - 10*u + 1) * x 2 + w * (2*u^2 - 5*u - 2) * x 3 := rfl
    have r2 : T x 2 = w * (2*u^2 - 5*u - 2) * x 0 + w * (u^2 + 10*u - 1) * x 1 + w * (3*u^3 - 18*u) * x 2 + w * (3 - 18*u^2) * x 3 := rfl
    have r3 : T x 3 = w * (u^2 + 10*u - 1) * x 0 + w * (-2*u^2 + 5*u + 2) * x 1 + w * (18*u^2 - 3) * x 2 + w * (3*u^3 - 18*u) * x 3 := rfl
    have e : ((3*u^3 - 18*u) * x 0 + (3 - 18*u^2) * x 1 + (-2*u^2 + 5*u + 2) * x 2 + (-u^2 - 10*u + 1) * x 3)^2 + ((18*u^2 - 3) * x 0 + (3*u^3 - 18*u) * x 1 + (-u^2 - 10*u + 1) * x 2 + (2*u^2 - 5*u - 2) * x 3)^2
        + ((2*u^2 - 5*u - 2) * x 0 + (u^2 + 10*u - 1) * x 1 + (3*u^3 - 18*u) * x 2 + (3 - 18*u^2) * x 3)^2 + ((u^2 + 10*u - 1) * x 0 + (-2*u^2 + 5*u + 2) * x 1 + (18*u^2 - 3) * x 2 + (3*u^3 - 18*u) * x 3)^2 =
        ((u^2 - 1)^2 + (5*u)^2) * (9*u^2 + 14) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) := by
      ring
    rw [Fin.sum_univ_four, Fin.sum_univ_four, r0, r1, r2, r3]
    linear_combination w^2 * e + (w^2 * (9*u^2 + 14) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3)) * hN
      + (u * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) * (w * (9*u^2 + 14) + 1)) * hw
  have hqT : ∀ z : Fin 4 → H,
      (∑ i, lam (ϖ * T z i * T z i)) = -(∑ i, lam ((-u * ϖ) * z i * z i)) := by
    intro z
    have e1 : (∑ i, lam (ϖ * T z i * T z i)) = lam (ϖ * ∑ i, T z i * T z i) := by
      rw [Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [mul_assoc])
    have e2 : (∑ i, lam ((-u * ϖ) * z i * z i)) = lam ((-u * ϖ) * ∑ i, z i * z i) := by
      rw [Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [mul_assoc])
    rw [e1, e2, hT z, ← map_neg]
    congr 1
    ring
  have hq2 : ∀ y, (∑ i, lam (ϖ * (T ∘ₗ φ') y i * (T ∘ₗ φ') y i)) =
      ∑ x : Fin 4 × Fin 4, (-(![((E.a : ℤ) : ℚ), ((E.a * E.two : ℤ) : ℚ), ((E.two * E.three : ℤ) : ℚ), ((E.three * E.four : ℤ) : ℚ)] x.1)) * y x ^ 2 := by
    intro y
    have e3 : (∑ i, lam (ϖ * (T ∘ₗ φ') y i * (T ∘ₗ φ') y i)) =
        ∑ i, lam (ϖ * T (φ' y) i * T (φ' y) i) := rfl
    rw [e3, hqT, hφ', ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have hV : Module.finrank ℚ (Fin 4 → H) = 16 := by
    rw [Module.finrank_pi_fintype]
    simp [hH]
  have I1 : 4 * ((if ((A.a : ℤ) : ℚ) < 0 then 1 else 0) + (if ((A.a * A.two : ℤ) : ℚ) < 0 then 1 else 0) + (if ((A.two * A.three : ℤ) : ℚ) < 0 then 1 else 0) + (if ((A.three * A.four : ℤ) : ℚ) < 0 then 1 else 0)) + 4 * ((if (0:ℚ) < -((E.a : ℤ) : ℚ) then 1 else 0) + (if (0:ℚ) < -((E.a * E.two : ℤ) : ℚ) then 1 else 0) + (if (0:ℚ) < -((E.two * E.three : ℤ) : ℚ) then 1 else 0) + (if (0:ℚ) < -((E.three * E.four : ℤ) : ℚ) then 1 else 0)) ≤ 16 :=
    inertia16 hV (fun x : Fin 4 → H => ∑ i, lam (ϖ * x i * x i)) φ (T ∘ₗ φ')
      ![((A.a : ℤ) : ℚ), ((A.a * A.two : ℤ) : ℚ), ((A.two * A.three : ℤ) : ℚ), ((A.three * A.four : ℤ) : ℚ)] (fun j => -(![((E.a : ℤ) : ℚ), ((E.a * E.two : ℤ) : ℚ), ((E.two * E.three : ℤ) : ℚ), ((E.three * E.four : ℤ) : ℚ)] j)) hφ hq2
  have I2 : 4 * ((if -((E.a : ℤ) : ℚ) < 0 then 1 else 0) + (if -((E.a * E.two : ℤ) : ℚ) < 0 then 1 else 0) + (if -((E.two * E.three : ℤ) : ℚ) < 0 then 1 else 0) + (if -((E.three * E.four : ℤ) : ℚ) < 0 then 1 else 0)) + 4 * ((if (0:ℚ) < ((A.a : ℤ) : ℚ) then 1 else 0) + (if (0:ℚ) < ((A.a * A.two : ℤ) : ℚ) then 1 else 0) + (if (0:ℚ) < ((A.two * A.three : ℤ) : ℚ) then 1 else 0) + (if (0:ℚ) < ((A.three * A.four : ℤ) : ℚ) then 1 else 0)) ≤ 16 :=
    inertia16 hV (fun x : Fin 4 → H => ∑ i, lam (ϖ * x i * x i)) (T ∘ₗ φ') φ
      (fun j => -(![((E.a : ℤ) : ℚ), ((E.a * E.two : ℤ) : ℚ), ((E.two * E.three : ℤ) : ℚ), ((E.three * E.four : ℤ) : ℚ)] j)) ![((A.a : ℤ) : ℚ), ((A.a * A.two : ℤ) : ℚ), ((A.two * A.three : ℤ) : ℚ), ((A.three * A.four : ℤ) : ℚ)] hq2 hφ
  simp only [cA, cB] at I1
  simp only [cC, cD] at I2
  show negCount A.a A.two A.three A.four + negCount E.a E.two E.three E.four = 4
  rw [index_eq _ _ _ _ nA1 nA2 nA3 nA4, index_eq _ _ _ _ nE1 nE2 nE3 nE4]
  exact count_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (posneg _ nA1) (posneg _ (mul_ne_zero nA1 nA2)) (posneg _ (mul_ne_zero nA2 nA3))
    (posneg _ (mul_ne_zero nA3 nA4))
    (posneg _ nE1) (posneg _ (mul_ne_zero nE1 nE2)) (posneg _ (mul_ne_zero nE2 nE3))
    (posneg _ (mul_ne_zero nE3 nE4)) I1 I2

end Algebra

/-! ### The concrete algebra `ℚ[X]/(g)` -/

open Polynomial in
/-- The quartic of `u = t + 2`, over `ℚ`. -/
noncomputable def gQ : ℚ[X] := X^4 - 9*X^3 + 23*X^2 - 14*X + 1

open Polynomial in
theorem gQ_natDegree : gQ.natDegree = 4 := by
  unfold gQ
  compute_degree!

theorem gQ_ne : gQ ≠ 0 := by
  intro h
  have h4 := gQ_natDegree
  rw [h] at h4
  simp at h4

noncomputable def uQ : AdjoinRoot gQ := AdjoinRoot.root gQ

theorem gQ_aeval {K : Type*} [CommRing K] [Algebra ℚ K] (x : K) :
    Polynomial.aeval x gQ = x^4 - 9*x^3 + 23*x^2 - 14*x + 1 := by
  have h9 : Polynomial.aeval x (9 : Polynomial ℚ) = 9 := map_ofNat _ 9
  have h23 : Polynomial.aeval x (23 : Polynomial ℚ) = 23 := map_ofNat _ 23
  have h14 : Polynomial.aeval x (14 : Polynomial ℚ) = 14 := map_ofNat _ 14
  simp [gQ, h9, h23, h14]

theorem uQ_rel : uQ^4 - 9*uQ^3 + 23*uQ^2 - 14*uQ + 1 = 0 := by
  rw [← gQ_aeval uQ]
  unfold uQ
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

theorem dimQ : (AdjoinRoot.powerBasis gQ_ne).dim = 4 := by
  rw [AdjoinRoot.powerBasis_dim, gQ_natDegree]

instance finQ : Module.Finite ℚ (AdjoinRoot gQ) := (AdjoinRoot.powerBasis gQ_ne).finite

theorem finrankQ : Module.finrank ℚ (AdjoinRoot gQ) = 4 := by
  rw [(AdjoinRoot.powerBasis gQ_ne).finrank, dimQ]

/-- The functional reading off the coefficient of `u³`. -/
noncomputable def lamQ : AdjoinRoot gQ →ₗ[ℚ] ℚ :=
  (AdjoinRoot.powerBasis gQ_ne).basis.constr ℚ (fun i => if (i : ℕ) = 3 then (1:ℚ) else 0)

theorem lamQ_pow (k : ℕ) (hk : k < 4) : lamQ (uQ^k) = if k = 3 then 1 else 0 := by
  have hb := (AdjoinRoot.powerBasis gQ_ne).basis.constr_basis ℚ
    (fun i => if (i : ℕ) = 3 then (1:ℚ) else 0) ⟨k, by rw [dimQ]; exact hk⟩
  rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen] at hb
  exact hb

theorem inertia (a b c d : ℤ) (A E : Gram)
    (hA : A.Rep (Bgram a b c d).toMatrix) (hE : E.Rep (Cgram a b c d).toMatrix)
    (nA1 : A.a ≠ 0) (nA2 : A.two ≠ 0) (nA3 : A.three ≠ 0) (nA4 : A.four ≠ 0)
    (nE1 : E.a ≠ 0) (nE2 : E.two ≠ 0) (nE3 : E.three ≠ 0) (nE4 : E.four ≠ 0) :
    A.index + E.index = 4 := by
  have hc : algebraMap ℚ (AdjoinRoot gQ) (1/2621) * 2621 = 1 := by
    rw [← map_ofNat (algebraMap ℚ (AdjoinRoot gQ)) 2621, ← map_mul]
    norm_num
  have hw : (algebraMap ℚ (AdjoinRoot gQ) (1/2621) * (9*uQ^2 - 81*uQ + 193)) * (9*uQ^2 + 14) = 1 := by
    linear_combination (81 * algebraMap ℚ (AdjoinRoot gQ) (1/2621)) * uQ_rel + hc
  have l0 : lamQ 1 = 0 := by simpa using lamQ_pow 0 (by norm_num)
  have l1 : lamQ uQ = 0 := by simpa using lamQ_pow 1 (by norm_num)
  have l2 : lamQ (uQ^2) = 0 := by simpa using lamQ_pow 2 (by norm_num)
  have l3 : lamQ (uQ^3) = 1 := by simpa using lamQ_pow 3 (by norm_num)
  exact inertia_abs finrankQ uQ _ uQ_rel hw lamQ l0 l1 l2 l3 a b c d A E hA hE
    nA1 nA2 nA3 nA4 nE1 nE2 nE3 nE4


/-! ## Assembly: the sign of `-r` for every norm element -/

theorem nz_of_odd (n : ℤ) (h : n.natAbs % 2 = 1) : n ≠ 0 := by
  rintro rfl
  simp at h

theorem general_jacobi (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (a b c d r : ℤ)
    (hD : (Bgram a b c d).four.natAbs = p)
    (hg : (p:ℤ) ∣ r^4 - 9*r^3 + 23*r^2 - 14*r + 1) (hπ : (p:ℤ) ∣ a + b*r + c*r^2 + d*r^3) :
    jacobiSym (-r) p = if (Bgram a b c d).four < 0 then -1 else 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A0, E0, rA0, rE0, fA0, fE0, hred, oa, ob, oc⟩ := start a b c d (by rw [hD]; exact hodd)
  obtain ⟨m1, m2, m3⟩ := Gram.red4_minors E0 A0 hred
  have oa' : A0.a.natAbs % 2 = 1 := by omega
  have ob' : A0.two.natAbs % 2 = 1 := by omega
  have oc' : A0.three.natAbs % 2 = 1 := by omega
  obtain ⟨A1, rchA, gA, fA1, mA1, mA2, mA3⟩ :=
    Gram.prepare A0 p hp hodd (by rw [fA0]; exact hD) oa' ob' oc'
  obtain ⟨E1, rchE, gE, fE1, mE1, mE2, mE3⟩ :=
    Gram.prepare E0 p hp hodd (by rw [fE0]; exact hD) oa ob oc
  have RA := rA0.reach rchA
  have RE := rE0.reach rchE
  have fA : A1.four = (Bgram a b c d).four := fA1.trans fA0
  have fE : E1.four = (Bgram a b c d).four := fE1.trans fE0
  have hpA : A1.four.natAbs = p := by rw [fA]; exact hD
  have hpE : E1.four.natAbs = p := by rw [fE]; exact hD
  have hi := inertia a b c d A1 E1 RA RE (nz_of_odd _ gA.oa) (nz_of_odd _ gA.ob)
    (nz_of_odd _ gA.oc) (nz_of_odd _ gA.od) (nz_of_odd _ gE.oa) (nz_of_odd _ gE.ob)
    (nz_of_odd _ gE.oc) (nz_of_odd _ gE.od)
  obtain ⟨X, hX⟩ := RA
  obtain ⟨Y, hY⟩ := RE
  obtain ⟨s0, k, hk⟩ := Gram.three_rel p a b c d r hg hπ A1 E1 X Y hX hY
  have cA : Int.gcd A1.three (p:ℤ) = 1 := by
    have h := gA.cd
    rw [hpA] at h
    exact h
  have cE : Int.gcd E1.three (p:ℤ) = 1 := by
    have h := gE.cd
    rw [hpE] at h
    exact h
  have nA : ¬ (p:ℤ) ∣ A1.three := gcd_one_not_dvd p hp A1.three p cA (dvd_refl p)
  have nE : ¬ (p:ℤ) ∣ E1.three := gcd_one_not_dvd p hp E1.three p cE (dvd_refl p)
  have pint : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have n1 : ¬ (p:ℤ) ∣ 1 := by
    intro h
    have h1 : (p:ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h
    exact hp.ne_one (by exact_mod_cast h1)
  have nr : ¬ (p:ℤ) ∣ r := by
    intro h
    apply n1
    have h2 : (p:ℤ) ∣ r * (r^3 - 9*r^2 + 23*r - 14) := Dvd.dvd.mul_right h _
    have h3 := dvd_sub hg h2
    have e : r^4 - 9*r^3 + 23*r^2 - 14*r + 1 - r * (r^3 - 9*r^2 + 23*r - 14) = 1 := by ring
    rw [e] at h3
    exact h3
  obtain ⟨t, v, htv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr cA
  have nt : ¬ (p:ℤ) ∣ t := by
    intro h
    apply n1
    rw [← htv]
    exact dvd_add (Dvd.dvd.mul_right h _) (Dvd.intro_left _ rfl)
  have ns0 : ¬ (p:ℤ) ∣ s0 := by
    intro h
    have h2 : (p:ℤ) ∣ A1.three * (E1.three * (-r)) := by
      have e : A1.three * (E1.three * (-r)) = (A1.three * (E1.three * (-r)) - s0^2) + s0 * s0 := by
        ring
      rw [e, hk]
      exact dvd_add (Dvd.intro _ rfl) (Dvd.dvd.mul_right h _)
    rcases pint.dvd_or_dvd h2 with h3 | h3
    · exact nA h3
    · rcases pint.dvd_or_dvd h3 with h4 | h4
      · exact nE h4
      · exact nr ((dvd_neg).mp h4)
  have nst : ¬ (p:ℤ) ∣ s0 * t := by
    intro h
    rcases pint.dvd_or_dvd h with h1 | h1
    · exact ns0 h1
    · exact nt h1
  have hgcd : Int.gcd (s0 * t) (A1.four.natAbs : ℤ) = 1 := by
    rw [hpA, Int.gcd_comm]
    exact Int.isCoprime_iff_gcd_eq_one.mp (int_coprime_of_not_dvd p hp _ nst)
  have hq : E1.three * (-r) ≡ A1.three * (s0 * t)^2 [ZMOD (A1.four.natAbs : ℤ)] := by
    rw [hpA]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(E1.three * (-r)) * v * (1 + A1.three * t) - A1.three * t^2 * k, ?_⟩
    linear_combination (E1.three * (-r) * (1 + A1.three * t)) * htv + (-(A1.three * t^2)) * hk
  have key := Gram.sign_of_certificate A1 E1 r (s0 * t) gA gE (fE.trans fA.symm)
    (by rw [mA1, mE1, m1]) (by rw [mA2, mE2, m2]) (by rw [mA3, mE3, m3]) hi hgcd hq
  rw [hpA, fA] at key
  exact key

/-- The norm of `a + b u + c u² + d u³`, as the determinant of the Hankel form. -/
def normU (a b c d : ℤ) : ℤ := (Bgram a b c d).four

theorem general_legendre (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a b c d r : ℤ) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (hN : (p:ℤ) = s * normU a b c d)
    (hg : (p:ℤ) ∣ r^4 - 9*r^3 + 23*r^2 - 14*r + 1) (hπ : (p:ℤ) ∣ a + b*r + c*r^2 + d*r^3) :
    legendreSym p (-r) = s := by
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp.out).resolve_left hp2
  have hpos : (0:ℤ) < p := by exact_mod_cast hp.out.pos
  unfold normU at hN
  rcases hs with rfl | rfl
  · have h4 : (Bgram a b c d).four = p := by linarith
    have key := general_jacobi p hp.out hodd a b c d r (by rw [h4]; simp) hg hπ
    rw [jacobiSym.legendreSym.to_jacobiSym, key, h4]
    simp [not_lt.mpr hpos.le]
  · have h4 : (Bgram a b c d).four = -p := by linarith
    have key := general_jacobi p hp.out hodd a b c d r (by rw [h4]; simp) hg hπ
    rw [jacobiSym.legendreSym.to_jacobiSym, key, h4]
    simp [hp.out.ne_zero]

end Tetrahedral

/-! ## Rule 1 for every split prime and every norm element -/
namespace TetrahedralSign
open Tetrahedral Tetrahedral.Minors

theorem normU_linear (x y : ℤ) : normU x y 0 0 = G x y := by
  simp only [normU, Gram.four, Bgram, mom, d4, d3, G]
  ring

example : normU 11 (-2) 0 0 = 599 := by decide

example : normU 2 6 (-6) 1 = -241 := by decide

/-- If `g` has the roots `r1, r2, r3, r4`, the Hankel determinant is the product of the values
of `a + b u + c u² + d u³` at the roots. -/
theorem vieta_norm {K : Type*} [CommRing K] (r1 r2 r3 r4 a b c d : K)
    (h1 : r1 + r2 + r3 + r4 = 9)
    (h2 : r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4 = 23)
    (h3 : r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4 = 14) (h4 : r1*r2*r3*r4 = 1) :
    pd4 (mom a b c d 0) (mom a b c d 1) (mom a b c d 2) (mom a b c d 3) (mom a b c d 2)
        (mom a b c d 3) (mom a b c d 4) (mom a b c d 4) (mom a b c d 5) (mom a b c d 6) =
      (a + b*r1 + c*r1^2 + d*r1^3) * (a + b*r2 + c*r2^2 + d*r2^3) * (a + b*r3 + c*r3^2 + d*r3^3) * (a + b*r4 + c*r4^2 + d*r4^3) := by
  simp only [pd4, mom]
  linear_combination (-((r1 + r2 + r3 + r4)^2*a^3*d + (r1 + r2 + r3 + r4)*(r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*a^2*b*d - 2*(r1 + r2 + r3 + r4)*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a^2*c*d + (r1 + r2 + r3 + r4)*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*b^2*d + 3*(r1 + r2 + r3 + r4)*(r1*r2*r3*r4)*a^2*d^2 - 3*(r1 + r2 + r3 + r4)*(r1*r2*r3*r4)*a*b*c*d + (r1 + r2 + r3 + r4)*(r1*r2*r3*r4)*b^3*d + (r1 + r2 + r3 + r4)*a^3*c + 9*(r1 + r2 + r3 + r4)*a^3*d + (r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)^2*a^2*c*d - 3*(r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a^2*d^2 + (r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*b*c*d - (r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*(r1*r2*r3*r4)*a*b*d^2 - 2*(r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*(r1*r2*r3*r4)*a*c^2*d + (r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*(r1*r2*r3*r4)*b^2*c*d - 3*(r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*a^3*d + (r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*a^2*b*c + 9*(r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*a^2*b*d - 2*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)^2*a*b*d^2 + (r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)^2*a*c^2*d - (r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*(r1*r2*r3*r4)*a*c*d^2 - 2*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*(r1*r2*r3*r4)*b^2*d^2 + (r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*(r1*r2*r3*r4)*b*c^2*d - (r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a^2*b*d - 2*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a^2*c^2 - 18*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a^2*c*d + (r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*b^2*c + 9*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*b^2*d + 3*(r1*r2*r3*r4)^2*a*d^3 - 3*(r1*r2*r3*r4)^2*b*c*d^2 + (r1*r2*r3*r4)^2*c^3*d + 5*(r1*r2*r3*r4)*a^2*c*d + 27*(r1*r2*r3*r4)*a^2*d^2 - (r1*r2*r3*r4)*a*b^2*d - 3*(r1*r2*r3*r4)*a*b*c^2 - 27*(r1*r2*r3*r4)*a*b*c*d + (r1*r2*r3*r4)*b^3*c + 9*(r1*r2*r3*r4)*b^3*d + a^3*b + 9*a^3*c + 81*a^3*d)) * h1 + (-((r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)^2*a^2*d^2 + (r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*b*d^2 - 2*(r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*(r1*r2*r3*r4)*a*c*d^2 + (r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*(r1*r2*r3*r4)*b^2*d^2 - 2*(r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*a^2*b*d + (r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*a^2*c^2 + 9*(r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*a^2*c*d + 23*(r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4)*a^2*d^2 + (r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)^2*a*c*d^2 - 3*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*(r1*r2*r3*r4)*a*d^3 + (r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*(r1*r2*r3*r4)*b*c*d^2 - (r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a^2*c*d - 27*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a^2*d^2 - 2*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*b^2*d + (r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*b*c^2 + 9*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*b*c*d + 23*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*b*d^2 - 2*(r1*r2*r3*r4)^2*b*d^3 + (r1*r2*r3*r4)^2*c^2*d^2 - 3*(r1*r2*r3*r4)*a^2*d^2 + 4*(r1*r2*r3*r4)*a*b*c*d - 9*(r1*r2*r3*r4)*a*b*d^2 - 2*(r1*r2*r3*r4)*a*c^3 - 18*(r1*r2*r3*r4)*a*c^2*d - 46*(r1*r2*r3*r4)*a*c*d^2 - 2*(r1*r2*r3*r4)*b^3*d + (r1*r2*r3*r4)*b^2*c^2 + 9*(r1*r2*r3*r4)*b^2*c*d + 23*(r1*r2*r3*r4)*b^2*d^2 - 2*a^3*c - 27*a^3*d + a^2*b^2 + 9*a^2*b*c + 35*a^2*b*d + 23*a^2*c^2 + 207*a^2*c*d + 529*a^2*d^2)) * h2 + (-((r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)^2*a*d^3 + (r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*(r1*r2*r3*r4)*b*d^3 + 3*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a^2*d^2 - 3*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*b*c*d - 18*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*b*d^2 + (r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*c^3 + 9*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*c^2*d + 23*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*c*d^2 + 14*(r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4)*a*d^3 + (r1*r2*r3*r4)^2*c*d^3 + 5*(r1*r2*r3*r4)*a*b*d^2 - (r1*r2*r3*r4)*a*c^2*d - 9*(r1*r2*r3*r4)*a*c*d^2 - 69*(r1*r2*r3*r4)*a*d^3 - 3*(r1*r2*r3*r4)*b^2*c*d - 18*(r1*r2*r3*r4)*b^2*d^2 + (r1*r2*r3*r4)*b*c^3 + 9*(r1*r2*r3*r4)*b*c^2*d + 23*(r1*r2*r3*r4)*b*c*d^2 + 14*(r1*r2*r3*r4)*b*d^3 + 3*a^3*d - 3*a^2*b*c - 9*a^2*b*d - 18*a^2*c^2 - 185*a^2*c*d - 579*a^2*d^2 + a*b^3 + 9*a*b^2*c + 35*a*b^2*d + 23*a*b*c^2 + 165*a*b*c*d + 277*a*b*d^2 + 14*a*c^3 + 126*a*c^2*d + 322*a*c*d^2 + 196*a*d^3)) * h3 + (-((r1*r2*r3*r4)^2*d^4 + 4*(r1*r2*r3*r4)*a*c*d^2 + 27*(r1*r2*r3*r4)*a*d^3 + 2*(r1*r2*r3*r4)*b^2*d^2 - 4*(r1*r2*r3*r4)*b*c^2*d - 27*(r1*r2*r3*r4)*b*c*d^2 - 46*(r1*r2*r3*r4)*b*d^3 + (r1*r2*r3*r4)*c^4 + 9*(r1*r2*r3*r4)*c^3*d + 23*(r1*r2*r3*r4)*c^2*d^2 + 14*(r1*r2*r3*r4)*c*d^3 + (r1*r2*r3*r4)*d^4 + 4*a^2*b*d + 2*a^2*c^2 + 45*a^2*c*d + 174*a^2*d^2 - 4*a*b^2*c - 9*a*b^2*d - 27*a*b*c^2 - 151*a*b*c*d - 137*a*b*d^2 - 46*a*c^3 - 428*a*c^2*d - 1180*a*c*d^2 - 939*a*d^3 + b^4 + 9*b^3*c + 35*b^3*d + 23*b^2*c^2 + 165*b^2*c*d + 279*b^2*d^2 + 14*b*c^3 + 122*b*c^2*d + 295*b*c*d^2 + 150*b*d^3 + c^4 + 9*c^3*d + 23*c^2*d^2 + 14*c*d^3 + d^4)) * h4

theorem rule1 (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (t1 t2 t3 t4 : ZMod p)
    (h1 : t1 + t2 + t3 + t4 = 1)
    (h2 : t1*t2 + t1*t3 + t1*t4 + t2*t3 + t2*t4 + t3*t4 = -7)
    (h3 : t1*t2*t3 + t1*t2*t4 + t1*t3*t4 + t2*t3*t4 = -2) (h4 : t1*t2*t3*t4 = 9)
    (a b c d s : ℤ) (hs : s = 1 ∨ s = -1) (hN : (p:ℤ) = s * normU a b c d)
    (β : ZMod p) (hβ : f β = 0) : IsSquare (-(β + 2)) ↔ s = 1 := by
  have v1 : (t1 + 2) + (t2 + 2) + (t3 + 2) + (t4 + 2) = 9 := by linear_combination h1
  have v2 : (t1 + 2)*(t2 + 2) + (t1 + 2)*(t3 + 2) + (t1 + 2)*(t4 + 2) + (t2 + 2)*(t3 + 2) + (t2 + 2)*(t4 + 2) + (t3 + 2)*(t4 + 2) = 23 := by
    linear_combination h2 + 6 * h1
  have v3 : (t1 + 2)*(t2 + 2)*(t3 + 2) + (t1 + 2)*(t2 + 2)*(t4 + 2) + (t1 + 2)*(t3 + 2)*(t4 + 2) + (t2 + 2)*(t3 + 2)*(t4 + 2) = 14 := by
    linear_combination h3 + 4 * h2 + 12 * h1
  have v4 : (t1 + 2)*(t2 + 2)*(t3 + 2)*(t4 + 2) = 1 := by
    linear_combination h4 + 2 * h3 + 4 * h2 + 8 * h1
  have hz : ((normU a b c d : ℤ) : ZMod p) = 0 := by
    have hc : ((s * normU a b c d : ℤ) : ZMod p) = 0 := by
      rw [← hN]
      simp
    rcases hs with rfl | rfl
    · simpa using hc
    · simpa using hc
  have e2 : pd4 (mom (a:ZMod p) b c d 0) (mom (a:ZMod p) b c d 1) (mom (a:ZMod p) b c d 2)
      (mom (a:ZMod p) b c d 3) (mom (a:ZMod p) b c d 2) (mom (a:ZMod p) b c d 3)
      (mom (a:ZMod p) b c d 4) (mom (a:ZMod p) b c d 4) (mom (a:ZMod p) b c d 5)
      (mom (a:ZMod p) b c d 6) = ((normU a b c d : ℤ) : ZMod p) := by
    simp only [normU, Gram.four, Bgram, mom, d4, d3, pd4]
    push_cast
    ring
  have hprod : ((a:ZMod p) + b*(t1 + 2) + c*(t1 + 2)^2 + d*(t1 + 2)^3) * ((a:ZMod p) + b*(t2 + 2) + c*(t2 + 2)^2 + d*(t2 + 2)^3)
      * ((a:ZMod p) + b*(t3 + 2) + c*(t3 + 2)^2 + d*(t3 + 2)^3) * ((a:ZMod p) + b*(t4 + 2) + c*(t4 + 2)^2 + d*(t4 + 2)^3) = 0 := by
    rw [← vieta_norm (t1 + 2) (t2 + 2) (t3 + 2) (t4 + 2) (a:ZMod p) b c d v1 v2 v3 v4, e2, hz]
  have main : ∀ ρ : ZMod p, ρ^4 - 9*ρ^3 + 23*ρ^2 - 14*ρ + 1 = 0 →
      (a:ZMod p) + b*ρ + c*ρ^2 + d*ρ^3 = 0 → (IsSquare (-(β + 2)) ↔ s = 1) := by
    intro ρ hgρ hπρ
    obtain ⟨r, rfl⟩ := ZMod.intCast_surjective ρ
    have hg : (p:ℤ) ∣ r^4 - 9*r^3 + 23*r^2 - 14*r + 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      exact hgρ
    have hπ : (p:ℤ) ∣ a + b*r + c*r^2 + d*r^3 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      exact hπρ
    have hleg := general_legendre p hp2 a b c d r s hs hN hg hπ
    have hr0 : ((-r : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have h5 : (r : ZMod p) = 0 := by simpa using h0
      rw [h5] at hgρ
      simp at hgρ
    have hsq : IsSquare ((-r : ℤ) : ZMod p) ↔ s = 1 := by
      rw [← legendreSym.eq_one_iff p hr0, hleg]
    have hfρ : f ((r : ZMod p) - 2) = 0 := by
      simp only [f]
      linear_combination hgρ
    have e : -(((r : ZMod p) - 2) + 2) = ((-r : ℤ) : ZMod p) := by
      push_cast
      ring
    by_cases hβρ : β = (r : ZMod p) - 2
    · rw [hβρ, e]
      exact hsq
    · rw [sign_well_defined p β _ hβ hfρ hβρ, e]
      exact hsq
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact main (t1 + 2) (by linear_combination (t1 + 2)^3 * v1 - (t1 + 2)^2 * v2 + (t1 + 2) * v3 - v4) h
      · exact main (t2 + 2) (by linear_combination (t2 + 2)^3 * v1 - (t2 + 2)^2 * v2 + (t2 + 2) * v3 - v4) h
    · exact main (t3 + 2) (by linear_combination (t3 + 2)^3 * v1 - (t3 + 2)^2 * v2 + (t3 + 2) * v3 - v4) h
  · exact main (t4 + 2) (by linear_combination (t4 + 2)^3 * v1 - (t4 + 2)^2 * v2 + (t4 + 2) * v3 - v4) h

end TetrahedralSign

/-! ## The determinant `normU` is the algebra norm; the two forms of the square test

This section is by GPT-6.3 Astra (OpenAI), from its review of `rule1` on 2026-12-22, copied here
from its chat output: `normU_of_power_basis`, `normU_Q`, `normU_Z`, the example for 163 and
`w_square_iff`.  The last statement, `rule1_w`, combines `rule1` with `w_square_iff`. -/

namespace Tetrahedral
open Minors Matrix
set_option maxHeartbeats 4000000

theorem normU_of_power_basis {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (u : S) (b : Module.Basis (Fin 4) R S) (hb : ∀ i, b i = u^(i : ℕ))
    (hu : u^4 - 9*u^3 + 23*u^2 - 14*u + 1 = 0) (a x c d : ℤ) :
    Algebra.norm R ((a : S) + x*u + c*u^2 + d*u^3) =
      (normU a x c d : R) := by
  have h0 : u * b 0 = b 1 := by simp [hb]
  have h1 : u * b 1 = b 2 := by simp [hb]; ring
  have h2 : u * b 2 = b 3 := by simp [hb]; ring
  have h3 : u * b 3 = -b 0 + (14:R) • b 1 - (23:R) • b 2 + (9:R) • b 3 := by
    simp [hb, Algebra.smul_def, map_ofNat]
    linear_combination hu
  have hM : Algebra.leftMulMatrix b u =
      !![0,0,0,-1; 1,0,0,14; 0,1,0,-23; 0,0,1,9] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    fin_cases j <;> fin_cases i <;>
      simp [h0, h1, h2, h3]
  rw [Algebra.norm_eq_matrix_det b]
  simp only [map_add, map_mul, map_pow, map_intCast, hM]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Matrix.intCast_apply, pow_succ, Matrix.mul_apply, normU, Gram.four, Bgram, mom, d4, d3]
  ring

/-- In `ℚ[X]/(g)`, `normU a b c d` is the norm of `a + b u + c u² + d u³`. -/
theorem normU_Q (a x c d : ℤ) :
    Algebra.norm ℚ ((a : AdjoinRoot gQ) + x*uQ + c*uQ^2 + d*uQ^3) =
      (normU a x c d : ℚ) := by
  apply normU_of_power_basis uQ
    ((AdjoinRoot.powerBasis gQ_ne).basis.reindex (Fin.castOrderIso dimQ).toEquiv) _ uQ_rel
  intro i
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
  rfl

open Polynomial in
/-- The quartic of `u = t + 2`, over `ℤ`. -/
noncomputable def gZ : ℤ[X] := X^4 - 9*X^3 + 23*X^2 - 14*X + 1

noncomputable def uZ : AdjoinRoot gZ := AdjoinRoot.root gZ

/-- In `ℤ[X]/(g)`, `normU a b c d` is the norm of `a + b u + c u² + d u³`. -/
theorem normU_Z (a x c d : ℤ) :
    Algebra.norm ℤ ((a : AdjoinRoot gZ) + x*uZ + c*uZ^2 + d*uZ^3) =
      normU a x c d := by
  have hm : gZ.Monic := by unfold gZ; monicity!
  have hd : (AdjoinRoot.powerBasis' hm).dim = 4 := by
    rw [AdjoinRoot.powerBasis'_dim]
    unfold gZ
    compute_degree!
  have hu : uZ^4 - 9*uZ^3 + 23*uZ^2 - 14*uZ + 1 = 0 := by
    have ev {S : Type} [CommRing S] [Algebra ℤ S] (z : S) :
        Polynomial.aeval z gZ = z^4 - 9*z^3 + 23*z^2 - 14*z + 1 := by
      simp [gZ, map_ofNat]
    rw [← ev uZ]
    unfold uZ
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simpa using normU_of_power_basis uZ
    ((AdjoinRoot.powerBasis' hm).basis.reindex (Fin.castOrderIso hd).toEquiv)
    (by
      intro i
      rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
      rfl) hu a x c d

/-- The ramified prime: 163 is (minus) a norm too.  `rule1` allows repeated roots, so it also
applies to p = 163; the reading of the sign as a Frobenius does not. -/
example : normU 23 (-38) 10 0 = -163 := by decide

end Tetrahedral

namespace TetrahedralSign

/-- For a root t of f in any commutative ring, t² − 8 is a square exactly when −(t + 2) is. -/
theorem w_square_iff {R : Type*} [CommRing R] (t : R) (ht : f t = 0) :
    IsSquare (t^2 - 8) ↔ IsSquare (-(t + 2)) := by
  unfold f at ht
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y * (-t^3 - 2*t^2 + 2*t + 4), ?_⟩
    linear_combination (-t^4 - 5*t^3 - 4*t^2 + 11*t + 14) * ht +
      (-t^3 - 2*t^2 + 2*t + 4)^2 * hy
  · rintro ⟨y, hy⟩
    refine ⟨y * (t^3 - 3*t^2 - 2*t + 7), ?_⟩
    linear_combination (t^3 - 3*t^2 - 3*t + 10) * ht +
      (t^3 - 3*t^2 - 2*t + 7)^2 * hy

/-- **Rule 1 with the radicand of the README**, w = t² − 8. -/
theorem rule1_w (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (t1 t2 t3 t4 : ZMod p)
    (h1 : t1 + t2 + t3 + t4 = 1)
    (h2 : t1*t2 + t1*t3 + t1*t4 + t2*t3 + t2*t4 + t3*t4 = -7)
    (h3 : t1*t2*t3 + t1*t2*t4 + t1*t3*t4 + t2*t3*t4 = -2)
    (h4 : t1*t2*t3*t4 = 9)
    (a b c d s : ℤ) (hs : s = 1 ∨ s = -1) (hN : (p:ℤ) = s * Tetrahedral.normU a b c d)
    (β : ZMod p) (hβ : f β = 0) : IsSquare (β^2 - 8) ↔ s = 1 :=
  (w_square_iff β hβ).trans (rule1 p hp2 t1 t2 t3 t4 h1 h2 h3 h4 a b c d s hs hN β hβ)

/-- **Rule 1, stated with the algebra norm.**  Let `p` be an odd prime modulo which `f` has four
roots, and let `p = s · N(a + b u + c u² + d u³)` with `s = ±1`, where `N` is the norm of
`ℤ[X]/(g)` over `ℤ` and `u` is the class of `X`.  Then for every root `β` of `f` modulo `p`,
`β² − 8` is a square exactly when `s = 1`. -/
theorem rule1_norm (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (t1 t2 t3 t4 : ZMod p)
    (h1 : t1 + t2 + t3 + t4 = 1)
    (h2 : t1*t2 + t1*t3 + t1*t4 + t2*t3 + t2*t4 + t3*t4 = -7)
    (h3 : t1*t2*t3 + t1*t2*t4 + t1*t3*t4 + t2*t3*t4 = -2)
    (h4 : t1*t2*t3*t4 = 9)
    (a b c d s : ℤ) (hs : s = 1 ∨ s = -1)
    (hN : (p:ℤ) = s * Algebra.norm ℤ ((a : AdjoinRoot Tetrahedral.gZ) + b * Tetrahedral.uZ
      + c * Tetrahedral.uZ^2 + d * Tetrahedral.uZ^3))
    (β : ZMod p) (hβ : f β = 0) : IsSquare (β^2 - 8) ↔ s = 1 :=
  rule1_w p hp2 t1 t2 t3 t4 h1 h2 h3 h4 a b c d s hs
    (by rw [hN, Tetrahedral.normU_Z]) β hβ

end TetrahedralSign

/-! ## The statements of `Challenge.lean`

The same results, stated without any auxiliary definition: the quartic `f` and the norm form `G`
are written out, and the ring is `ℤ[X]/(g)` with `g` written out.  These are the declarations
that Comparator matches against `Challenge.lean`. -/

namespace Tetrahedral163

open Polynomial

theorem sign_well_defined (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (ha : a ^ 4 - a ^ 3 - 7 * a ^ 2 + 2 * a + 9 = 0)
    (hb : b ^ 4 - b ^ 3 - 7 * b ^ 2 + 2 * b + 9 = 0) (hab : a ≠ b) :
    IsSquare (-(a + 2)) ↔ IsSquare (-(b + 2)) :=
  TetrahedralSign.sign_well_defined p a b ha hb hab

theorem w_square_iff {R : Type*} [CommRing R] (t : R)
    (ht : t ^ 4 - t ^ 3 - 7 * t ^ 2 + 2 * t + 9 = 0) :
    IsSquare (t ^ 2 - 8) ↔ IsSquare (-(t + 2)) :=
  TetrahedralSign.w_square_iff t ht

theorem rule1_linear (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : IsCoprime x y) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hG : (p : ℤ) = s * (x ^ 4 + 9 * x ^ 3 * y + 23 * x ^ 2 * y ^ 2 + 14 * x * y ^ 3 + y ^ 4))
    (b : ZMod p) (hb : b ^ 4 - b ^ 3 - 7 * b ^ 2 + 2 * b + 9 = 0) :
    IsSquare (-(b + 2)) ↔ s = 1 :=
  TetrahedralSign.rule1_linear p hp2 x y hx hy hxy s hs hG b hb

theorem rule1 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (t1 t2 t3 t4 : ZMod p)
    (h1 : t1 + t2 + t3 + t4 = 1)
    (h2 : t1 * t2 + t1 * t3 + t1 * t4 + t2 * t3 + t2 * t4 + t3 * t4 = -7)
    (h3 : t1 * t2 * t3 + t1 * t2 * t4 + t1 * t3 * t4 + t2 * t3 * t4 = -2)
    (h4 : t1 * t2 * t3 * t4 = 9)
    (a b c d s : ℤ) (hs : s = 1 ∨ s = -1)
    (u : AdjoinRoot (X ^ 4 - 9 * X ^ 3 + 23 * X ^ 2 - 14 * X + 1 : ℤ[X]))
    (hu : u = AdjoinRoot.root _)
    (hN : (p : ℤ) = s * Algebra.norm ℤ (a + b * u + c * u ^ 2 + d * u ^ 3))
    (β : ZMod p) (hβ : β ^ 4 - β ^ 3 - 7 * β ^ 2 + 2 * β + 9 = 0) :
    IsSquare (β ^ 2 - 8) ↔ s = 1 := by
  subst hu
  exact TetrahedralSign.rule1_norm p hp2 t1 t2 t3 t4 h1 h2 h3 h4 a b c d s hs hN β hβ

end Tetrahedral163

#print axioms TetrahedralSign.sign_well_defined
#print axioms TetrahedralSign.rule1_linear
#print axioms Tetrahedral.Gram.sign_of_certificate
#print axioms Tetrahedral.general_legendre
#print axioms TetrahedralSign.rule1
#print axioms Tetrahedral.normU_Q
#print axioms Tetrahedral.normU_Z
#print axioms TetrahedralSign.w_square_iff
#print axioms TetrahedralSign.rule1_w
#print axioms TetrahedralSign.rule1_norm
#print axioms Tetrahedral163.sign_well_defined
#print axioms Tetrahedral163.w_square_iff
#print axioms Tetrahedral163.rule1_linear
#print axioms Tetrahedral163.rule1
