import Mathlib

/-!
# The tetrahedral sign for conductor 163: what Lean checks

`f = t⁴ − t³ − 7t² + 2t + 9`.

1. `sign_well_defined`. For two distinct roots `a`, `b` of `f` in any field, the product
   `(a + 2)(b + 2)` is a nonzero square, by an explicit polynomial identity. Hence, modulo a
   prime `p`, `−(a + 2)` is a square exactly when `−(b + 2)` is: the Legendre symbol that
   defines the sign of `p` does not depend on the root.

2. `rule1_linear`. Rule 1 for the primes `p = ±G x y`, where
   `G x y = x⁴ + 9x³y + 23x²y² + 14xy³ + y⁴` is the norm of `x + y (t + 2)`: for every root `b`
   of `f` modulo `p`, `−(b + 2)` is a square exactly when `p = +G x y`.

Rule 1 for a general norm element `a + bt + ct² + dt³` is not proved in this file; see
`note/proof.md` for the proof on paper.

The certificate `H`, `P` in part 1 was found by GPT-6.3 Astra (OpenAI); the Lean proofs were
written by Claude (Anthropic).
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

#print axioms TetrahedralSign.sign_well_defined
#print axioms TetrahedralSign.jacobi_linear
#print axioms TetrahedralSign.rule1_linear
