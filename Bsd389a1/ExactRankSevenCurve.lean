import Mathlib.Data.ZMod.Basic
import Bsd389a1.ExactRankSixCurve

/-!
# Exact Mordell–Weil Rank 7 (`n = 797507543735`)

Proves:
- `mwRank_797507543735_eq_seven`: `mwRank 797507543735 = 7`
- `isCongruentNumber_797507543735`: `IsCongruentNumber 797507543735`
- `twoIsogenyShaBound_797507543735_eq_one`: `twoIsogenyShaBound 797507543735 32 16 = 1`
-/

namespace Bsd389a1

open WeierstrassCurve

section ExactRankSevenCurve

/-! ### 1. Seven Explicit Generators and Lower Bound `7 ≤ mwRank 797507543735` -/

def E797507543735_P1 : (En (797507543735 : ℚ)).toAffine.Point :=
  .some (-1277713967517785 / 3249) (-80575384474286923349800 / 185193)
    (En_nonsingular_of_eq (by norm_num) (by norm_num))

def E797507543735_P2 : (En (797507543735 : ℚ)).toAffine.Point :=
  .some (-19048634450944 / 25) (-25695209755577884704 / 125)
    (En_nonsingular_of_eq (by norm_num) (by norm_num))

def E797507543735_P3 : (En (797507543735 : ℚ)).toAffine.Point :=
  .some (-107402609694670465 / 134689) (-545212635933813967818300 / 49430863)
    (En_nonsingular_of_eq (by norm_num) (by norm_num))

def E797507543735_Q1 : (EnDual (797507543735 : ℚ)).toAffine.Point :=
  .some 271731252240 843426484654576200
    (EnDual_nonsingular_of_eq (by norm_num) (by norm_num))

def E797507543735_Q2 : (EnDual (797507543735 : ℚ)).toAffine.Point :=
  .some 925122632660 1773512779897935700
    (EnDual_nonsingular_of_eq (by norm_num) (by norm_num))

def E797507543735_Q3 : (EnDual (797507543735 : ℚ)).toAffine.Point :=
  .some (127785603163241 / 100) (2310322661643813128789 / 1000)
    (EnDual_nonsingular_of_eq (by norm_num) (by norm_num))

def E797507543735_Q4 : (EnDual (797507543735 : ℚ)).toAffine.Point :=
  .some (145095500020572585 / 5776) (55380210643044513292015125 / 438976)
    (EnDual_nonsingular_of_eq (by norm_num) (by norm_num))

def E797507543735_P4 : (En (797507543735 : ℚ)).toAffine.Point :=
  phiHatPoint (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_Q1

def E797507543735_P5 : (En (797507543735 : ℚ)).toAffine.Point :=
  phiHatPoint (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_Q2

def E797507543735_P6 : (En (797507543735 : ℚ)).toAffine.Point :=
  phiHatPoint (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_Q3

def E797507543735_P7 : (En (797507543735 : ℚ)).toAffine.Point :=
  phiHatPoint (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_Q4

private lemma E797507543735_alphaHom_P1 :
    alphaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_P1 =
    Additive.ofMul (QuotientGroup.mk (Units.mk0 (-1174532465 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  have ha : alpha (797507543735 : ℚ) E797507543735_P1 = -1277713967517785 / 3249 := by
    simpa [E797507543735_P1] using alpha_some_ne_zero (n := (797507543735 : ℚ))
      (x := -1277713967517785 / 3249) (y := -80575384474286923349800 / 185193) (by norm_num)
      (En_nonsingular_of_eq (by norm_num) (by norm_num))
  rw [ha]; exact ⟨1043 / 57, by norm_num, by norm_num⟩

private lemma E797507543735_alphaHom_P2 :
    alphaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_P2 =
    Additive.ofMul (QuotientGroup.mk (Units.mk0 (-7747681 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  have ha : alpha (797507543735 : ℚ) E797507543735_P2 = -19048634450944 / 25 := by
    simpa [E797507543735_P2] using alpha_some_ne_zero (n := (797507543735 : ℚ))
      (x := -19048634450944 / 25) (y := -25695209755577884704 / 125) (by norm_num)
      (En_nonsingular_of_eq (by norm_num) (by norm_num))
  rw [ha]; exact ⟨1568 / 5, by norm_num, by norm_num⟩

private lemma E797507543735_alphaHom_P3 :
    alphaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_P3 =
    Additive.ofMul (QuotientGroup.mk (Units.mk0 (-865 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  have ha : alpha (797507543735 : ℚ) E797507543735_P3 = -107402609694670465 / 134689 := by
    simpa [E797507543735_P3] using alpha_some_ne_zero (n := (797507543735 : ℚ))
      (x := -107402609694670465 / 134689) (y := -545212635933813967818300 / 49430863) (by norm_num)
      (En_nonsingular_of_eq (by norm_num) (by norm_num))
  rw [ha]; exact ⟨11142929 / 367, by norm_num, by norm_num⟩

private lemma E797507543735_alphaHom_P4 :
    alphaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_P4 = 0 :=
  phiHatPoint_mem_ker_alphaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_Q1

private lemma E797507543735_alphaHom_P5 :
    alphaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_P5 = 0 :=
  phiHatPoint_mem_ker_alphaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_Q2

private lemma E797507543735_alphaHom_P6 :
    alphaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_P6 = 0 :=
  phiHatPoint_mem_ker_alphaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_Q3

private lemma E797507543735_alphaHom_P7 :
    alphaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_P7 = 0 :=
  phiHatPoint_mem_ker_alphaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_Q4

private lemma E797507543735_betaHom_P4 :
    betaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_P4 =
    Additive.ofMul (QuotientGroup.mk (Units.mk0 (865 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  dsimp only [E797507543735_P4, E797507543735_Q1, phiHatPoint]
  split_ifs with hX
  · norm_num at hX
  · have hx_ne : phiHatX 797507543735 271731252240 843426484654576200 ≠ 797507543735 := by
      unfold phiHatX; norm_num
    rw [beta_some_ne_n hx_ne]
    refine ⟨(271731252240 - 2 * 797507543735) / (2 * 271731252240) * 17724, by norm_num, ?_⟩
    unfold phiHatX; norm_num

private lemma E797507543735_betaHom_P5 :
    betaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_P5 =
    Additive.ofMul (QuotientGroup.mk (Units.mk0 (399365 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  dsimp only [E797507543735_P5, E797507543735_Q2, phiHatPoint]
  split_ifs with hX
  · norm_num at hX
  · have hx_ne : phiHatX 797507543735 925122632660 1773512779897935700 ≠ 797507543735 := by
      unfold phiHatX; norm_num
    rw [beta_some_ne_n hx_ne]
    refine ⟨(925122632660 - 2 * 797507543735) / (2 * 925122632660) * 1522, by norm_num, ?_⟩
    unfold phiHatX; norm_num

private lemma E797507543735_betaHom_P6 :
    betaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_P6 =
    Additive.ofMul (QuotientGroup.mk (Units.mk0 (1357841 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  dsimp only [E797507543735_P6, E797507543735_Q3, phiHatPoint]
  split_ifs with hX
  · norm_num at hX
  · have hx_ne : phiHatX 797507543735 (127785603163241 / 100) (2310322661643813128789 / 1000) ≠
        797507543735 := by unfold phiHatX; norm_num
    rw [beta_some_ne_n hx_ne]
    refine ⟨(127785603163241 / 100 - 2 * 797507543735) / (2 * (127785603163241 / 100)) * (9701 / 10),
      by norm_num, ?_⟩
    unfold phiHatX; norm_num

private lemma E797507543735_betaHom_P7 :
    betaHom (by norm_num : (797507543735 : ℚ) ≠ 0) E797507543735_P7 =
    Additive.ofMul (QuotientGroup.mk (Units.mk0 (6701744065 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  dsimp only [E797507543735_P7, E797507543735_Q4, phiHatPoint]
  split_ifs with hX
  · norm_num at hX
  · have hx_ne : phiHatX 797507543735 (145095500020572585 / 5776) (55380210643044513292015125 / 438976) ≠
        797507543735 := by unfold phiHatX; norm_num
    rw [beta_some_ne_n hx_ne]
    refine ⟨(145095500020572585 / 5776 - 2 * 797507543735) /
      (2 * (145095500020572585 / 5776)) * (4653 / 76), by norm_num, ?_⟩
    unfold phiHatX; norm_num

private lemma zmod2_cases' (y : ZMod 2) : y = 0 ∨ y = 1 := by
  fin_cases y <;> [left; right] <;> rfl

private lemma mul_zmod2_cases' (a : Multiplicative (ZMod 2)) :
    a = 1 ∨ a = Multiplicative.ofAdd 1 := by
  rcases zmod2_cases' (Multiplicative.toAdd a) with h | h
  · left; exact Multiplicative.toAdd.injective h
  · right; exact Multiplicative.toAdd.injective h

private lemma mul_zmod2_eq_ofAdd_ite (a : Multiplicative (ZMod 2)) {P : Prop} [Decidable P]
    (h : a = 1 ↔ ¬ P) : a = Multiplicative.ofAdd (if P then (1 : ZMod 2) else 0) := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte]
    rcases mul_zmod2_cases' a with ha | ha
    · exact absurd (h.mp ha) (not_not.mpr hP)
    · exact ha
  · simp only [hP, ↓reduceIte, ofAdd_zero]
    exact h.mpr hP

private lemma mul_zmod2_prod4_eq_one {a₁ a₂ a₃ a₄ : Multiplicative (ZMod 2)}
    {P₁ P₂ P₃ P₄ : Prop} [Decidable P₁] [Decidable P₂] [Decidable P₃] [Decidable P₄]
    (h₁ : a₁ = 1 ↔ ¬ P₁) (h₂ : a₂ = 1 ↔ ¬ P₂) (h₃ : a₃ = 1 ↔ ¬ P₃) (h₄ : a₄ = 1 ↔ ¬ P₄)
    (hev : Even ((if P₁ then 1 else 0) + (if P₂ then 1 else 0) +
      (if P₃ then 1 else 0) + (if P₄ then 1 else 0))) :
    a₁ * a₂ * a₃ * a₄ = 1 := by
  rw [mul_zmod2_eq_ofAdd_ite _ h₁, mul_zmod2_eq_ofAdd_ite _ h₂,
      mul_zmod2_eq_ofAdd_ite _ h₃, mul_zmod2_eq_ofAdd_ite _ h₄,
      ← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
  rcases hev with ⟨k, hk⟩
  have hsum : ((if P₁ then (1 : ZMod 2) else 0) + (if P₂ then 1 else 0) +
      (if P₃ then 1 else 0) + (if P₄ then 1 else 0)) = ((k + k : ℕ) : ZMod 2) := by
    have := congrArg (Nat.cast : ℕ → ZMod 2) hk
    simpa [apply_ite (Nat.cast : ℕ → ZMod 2)] using this
  rw [hsum, Nat.cast_add, CharTwo.add_self_eq_zero, ofAdd_zero]

private lemma mul_zmod2_eq_prod4 {a₀ a₁ a₂ a₃ a₄ : Multiplicative (ZMod 2)}
    {P₀ P₁ P₂ P₃ P₄ : Prop} [Decidable P₀] [Decidable P₁] [Decidable P₂] [Decidable P₃] [Decidable P₄]
    (h₀ : a₀ = 1 ↔ ¬ P₀) (h₁ : a₁ = 1 ↔ ¬ P₁) (h₂ : a₂ = 1 ↔ ¬ P₂)
    (h₃ : a₃ = 1 ↔ ¬ P₃) (h₄ : a₄ = 1 ↔ ¬ P₄)
    (hev : Even ((if P₀ then 1 else 0) + (if P₁ then 1 else 0) + (if P₂ then 1 else 0) +
      (if P₃ then 1 else 0) + (if P₄ then 1 else 0))) :
    a₀ = a₁ * a₂ * a₃ * a₄ := by
  rw [mul_zmod2_eq_ofAdd_ite _ h₀, mul_zmod2_eq_ofAdd_ite _ h₁,
      mul_zmod2_eq_ofAdd_ite _ h₂, mul_zmod2_eq_ofAdd_ite _ h₃,
      mul_zmod2_eq_ofAdd_ite _ h₄, ← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
  congr 1
  rcases hev with ⟨k, hk⟩
  have hsum : ((if P₀ then (1 : ZMod 2) else 0) +
      ((if P₁ then (1 : ZMod 2) else 0) + (if P₂ then 1 else 0) +
      (if P₃ then 1 else 0) + (if P₄ then 1 else 0))) = 0 := by
    have h0 := congrArg (Nat.cast : ℕ → ZMod 2) hk
    simp only [apply_ite (Nat.cast : ℕ → ZMod 2), Nat.cast_add, CharTwo.add_self_eq_zero,
      Nat.cast_one, Nat.cast_zero] at h0
    linear_combination h0
  exact CharTwo.add_eq_zero.mp hsum

private lemma mul_toAdd_mul' (x y : Multiplicative (ZMod 2)) :
    Multiplicative.toAdd (x * y) = Multiplicative.toAdd x + Multiplicative.toAdd y := rfl

private lemma mul_toAdd_one' :
    Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 := rfl

private lemma mul_zmod2_eq_of_decide_eq' (a b : Multiplicative (ZMod 2))
    (h : decide (a = 1) = decide (b = 1)) : a = b := by
  rcases mul_zmod2_cases' a with rfl | rfl <;> rcases mul_zmod2_cases' b with rfl | rfl
  · rfl
  · exfalso; simp at h
  · exfalso; simp at h
  · rfl

private lemma padicParity_int_eq_one_of_not_dvd' {p : ℕ} (hp : p.Prime) {m : ℤ}
    (hm : m ≠ 0) (hnd : ¬ (p : ℤ) ∣ m) :
    padicParity p (QuotientGroup.mk (Units.mk0 (m : ℚ) (by exact_mod_cast hm))) = 1 := by
  rw [padicParity_mk_eq_one_iff hp, Units.val_mk0]
  simpa using (padicValRat_int_zero_of_not_dvd' hp hnd ▸ ⟨0, rfl⟩ : Even (padicValRat p (m : ℚ)))

private lemma padicParity_prime_ne_one' {p : ℕ} (hp : p.Prime) :
    padicParity p (QuotientGroup.mk (Units.mk0 (p : ℚ) (by exact_mod_cast hp.ne_zero))) ≠ 1 := by
  intro h
  rw [padicParity_mk_eq_one_iff hp, Units.val_mk0, padicValRat_prime_self' hp] at h
  obtain ⟨k, hk⟩ := h; omega

private lemma padicParity_toAdd_ne_one' {a : Multiplicative (ZMod 2)} (ha : a ≠ 1) :
    Multiplicative.toAdd a = 1 := by
  rcases mul_zmod2_cases' a with rfl | rfl
  · exact absurd rfl ha
  · rfl

private lemma padicValRat_int_eq_one' {p : ℕ} (hp : p.Prime) {a b : ℤ} (hb0 : b ≠ 0)
    (hab : a = (p : ℤ) * b) (hnd : ¬ (p : ℤ) ∣ b) :
    padicValRat p (a : ℚ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [hab, Int.cast_mul, Int.cast_natCast,
      padicValRat.mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hb0),
      padicValRat_prime_self' hp, padicValRat_int_zero_of_not_dvd' hp hnd, add_zero]

private lemma sqClass_eq_imp_padicValRat_even_iff' {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (QuotientGroup.mk (Units.mk0 x hx) : SqClass) = QuotientGroup.mk (Units.mk0 y hy)) :
    Even (padicValRat p x) ↔ Even (padicValRat p y) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0] at h
  obtain ⟨c, hc0, hxy⟩ := h
  rw [hxy, padicValRat.mul hy (pow_ne_zero 2 hc0), padicValRat.pow]
  simp [Int.even_add]

private lemma sep_by_two_primes' {Q : (En (797507543735 : ℚ)).toAffine.Point} {x : ℚ} (hx : x ≠ 0)
    (hQ : alphaHom (by norm_num : (797507543735 : ℚ) ≠ 0) Q = Additive.ofMul (QuotientGroup.mk (Units.mk0 x hx)))
    {p₁ p₂ : ℕ} (hp1 : Nat.Prime p₁) (hp2 : Nat.Prime p₂)
    (h1 : ¬ Even (padicValRat p₁ x)) (h2 : Even (padicValRat p₂ x))
    (h2d : (p₂ : ℤ) ∣ 797507543735) (h2n : ¬ (p₂ : ℤ) ^ 2 ∣ 797507543735) :
    let hnQ : (797507543735 : ℚ) ≠ 0 := by norm_num
    alphaHom hnQ Q ≠ 0 ∧
    alphaHom hnQ Q ≠ alphaHom hnQ (.some 0 0 (En_nonsingular_of_eq hnQ (by ring))) ∧
    alphaHom hnQ Q ≠ alphaHom hnQ (.some 797507543735 0 (En_nonsingular_of_eq hnQ (by ring))) ∧
    alphaHom hnQ Q ≠ alphaHom hnQ (.some (-797507543735) 0 (En_nonsingular_of_eq hnQ (by ring))) := by
  intro hnQ
  have hneq_mk : ∀ {R : (En (797507543735 : ℚ)).toAffine.Point} {y : ℚ} (hy : y ≠ 0),
      alphaHom hnQ R = Additive.ofMul (QuotientGroup.mk (Units.mk0 y hy)) →
      (∀ p, Nat.Prime p → ¬ (Even (padicValRat p x) ↔ Even (padicValRat p y)) →
        alphaHom hnQ Q ≠ alphaHom hnQ R) := by
    intro R y hy hR p hp hdiff heq
    rw [hQ, hR] at heq
    exact hdiff (sqClass_eq_imp_padicValRat_even_iff' hp hx hy (congrArg Additive.toMul heq))
  have h_n_odd : ¬ Even (padicValRat p₂ (797507543735 : ℚ)) := by
    obtain ⟨k, hk⟩ := h2d
    have hk0 : k ≠ 0 := fun h => by norm_num [h] at hk
    have hpk : ¬ (p₂ : ℤ) ∣ k := fun h => h2n (by rw [hk, pow_two]; exact mul_dvd_mul_left _ h)
    have hv := padicValRat_int_eq_one' hp2 hk0 hk hpk
    rw [Int.cast_ofNat] at hv; rw [hv]; decide
  have h_negn_odd : ¬ Even (padicValRat p₂ (-797507543735 : ℚ)) := by
    have : Fact p₂.Prime := ⟨hp2⟩
    rw [padicValRat.neg]; exact h_n_odd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    rw [hQ] at h0
    have h1eq : (QuotientGroup.mk (Units.mk0 x hx) : SqClass) = QuotientGroup.mk (Units.mk0 (1 : ℚ) (by norm_num)) := by
      rw [show (Units.mk0 (1 : ℚ) (by norm_num) : ℚˣ) = 1 from Units.ext rfl, QuotientGroup.mk_one]
      exact congrArg Additive.toMul h0
    exact h1 ((sqClass_eq_imp_padicValRat_even_iff' hp1 hx (by norm_num) h1eq).mpr (by simp))
  · apply hneq_mk (y := -1) (by norm_num)
    · apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext
      exact alpha_some_zero (797507543735 : ℚ) 0 (En_nonsingular_of_eq hnQ (by ring))
    · exact hp1
    · intro hiff; apply h1; exact hiff.mpr (by simp)
  · apply hneq_mk (y := 797507543735) (by norm_num)
    · apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext
      exact alpha_some_ne_zero (n := (797507543735 : ℚ)) (x := 797507543735) (y := 0) (by norm_num)
        (En_nonsingular_of_eq hnQ (by ring))
    · exact hp2
    · intro hiff; exact h_n_odd (hiff.mp h2)
  · apply hneq_mk (y := -797507543735) (by norm_num)
    · apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext
      exact alpha_some_ne_zero (n := (797507543735 : ℚ)) (x := -797507543735) (y := 0) (by norm_num)
        (En_nonsingular_of_eq hnQ (by ring))
    · exact hp2
    · intro hiff; exact h_negn_odd (hiff.mp h2)

theorem E797507543735_linearIndependent :
    LinearIndependent ℤ ![E797507543735_P1, E797507543735_P2, E797507543735_P3,
      E797507543735_P4, E797507543735_P5, E797507543735_P6, E797507543735_P7] := by
  have hn : (0 : ℤ) < 797507543735 := by norm_num
  have hnQ : (797507543735 : ℚ) ≠ 0 := by norm_num
  refine linearIndependent_of_deltaHom_descent hn
    ![E797507543735_P1, E797507543735_P2, E797507543735_P3,
      E797507543735_P4, E797507543735_P5, E797507543735_P6, E797507543735_P7] ?_
  intro e he01 he_ne
  set Q := ∑ i : Fin 7, e i • ![E797507543735_P1, E797507543735_P2, E797507543735_P3,
    E797507543735_P4, E797507543735_P5, E797507543735_P6, E797507543735_P7] i
  have hαQ : alphaHom hnQ Q =
      e 0 • alphaHom hnQ E797507543735_P1 + e 1 • alphaHom hnQ E797507543735_P2 +
      e 2 • alphaHom hnQ E797507543735_P3 := by
    dsimp only [Q]
    simp only [Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_add, map_zsmul, E797507543735_alphaHom_P4, E797507543735_alphaHom_P5,
      E797507543735_alphaHom_P6, E797507543735_alphaHom_P7, zsmul_zero, add_zero]
  have ofMul_mk_add : ∀ {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0),
      (Additive.ofMul (QuotientGroup.mk (Units.mk0 x hx)) : Additive SqClass) +
      (Additive.ofMul (QuotientGroup.mk (Units.mk0 y hy)) : Additive SqClass) =
      Additive.ofMul (QuotientGroup.mk (Units.mk0 (x * y) (mul_ne_zero hx hy))) := by
    intro x y hx hy
    rw [← ofMul_mul, ← QuotientGroup.mk_mul]; congr 2; exact Units.ext rfl
  by_cases h13 : e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0
  · rcases h13 with ⟨he0, he1, he2⟩
    have hα0 : alphaHom hnQ Q = 0 := by rw [hαQ, he0, he1, he2]; simp
    let T0 : (En (797507543735 : ℚ)).toAffine.Point := .some 0 0 (En_nonsingular_of_eq hnQ (by ring))
    let T1 : (En (797507543735 : ℚ)).toAffine.Point := .some 797507543735 0 (En_nonsingular_of_eq hnQ (by ring))
    let T2 : (En (797507543735 : ℚ)).toAffine.Point := .some (-797507543735) 0 (En_nonsingular_of_eq hnQ (by ring))
    have hα_ne_T0 : alphaHom hnQ Q ≠ alphaHom hnQ T0 := by
      rw [hα0]
      intro heq
      have hR : alphaHom hnQ T0 = Additive.ofMul (QuotientGroup.mk (Units.mk0 (-1 : ℚ) (by norm_num))) := by
        apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext
        exact alpha_some_zero (797507543735 : ℚ) 0 (En_nonsingular_of_eq hnQ (by ring))
      rw [hR] at heq
      have h1 : (QuotientGroup.mk (1 : ℚˣ) : SqClass) = QuotientGroup.mk (Units.mk0 (-1 : ℚ) (by norm_num)) :=
        congrArg Additive.toMul heq
      rw [quotient_mk_eq_iff_sqEquiv] at h1
      obtain ⟨r, _, hr⟩ := h1
      rw [Units.val_mk0, Units.val_one] at hr
      linarith [sq_nonneg r]
    have hα_ne_T1 : alphaHom hnQ Q ≠ alphaHom hnQ T1 := by
      rw [hα0]
      intro heq
      have hR : alphaHom hnQ T1 = Additive.ofMul (QuotientGroup.mk (Units.mk0 (797507543735 : ℚ) (by norm_num))) := by
        apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext
        exact alpha_some_ne_zero (n := (797507543735 : ℚ)) (x := 797507543735) (y := 0) (by norm_num)
          (En_nonsingular_of_eq hnQ (by ring))
      rw [hR] at heq
      have h1 : (QuotientGroup.mk (Units.mk0 (1 : ℚ) (by norm_num)) : SqClass) =
          QuotientGroup.mk (Units.mk0 (797507543735 : ℚ) (by norm_num)) := by
        rw [show (Units.mk0 (1 : ℚ) (by norm_num) : ℚˣ) = 1 from Units.ext rfl, QuotientGroup.mk_one]
        exact congrArg Additive.toMul heq
      have hev := (sqClass_eq_imp_padicValRat_even_iff' (by norm_num : Nat.Prime 5) (by norm_num) (by norm_num) h1).mp (by simp)
      have hv : padicValRat 5 (797507543735 : ℚ) = 1 := by
        simpa using padicValRat_int_eq_one' (by norm_num : Nat.Prime 5) (a := 797507543735) (b := 159501508747)
          (by norm_num) (by norm_num) (by norm_num)
      rw [hv] at hev; norm_num at hev
    have hα_ne_T2 : alphaHom hnQ Q ≠ alphaHom hnQ T2 := by
      rw [hα0]
      intro heq
      have hR : alphaHom hnQ T2 = Additive.ofMul (QuotientGroup.mk (Units.mk0 (-797507543735 : ℚ) (by norm_num))) := by
        apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext
        exact alpha_some_ne_zero (n := (797507543735 : ℚ)) (x := -797507543735) (y := 0) (by norm_num)
          (En_nonsingular_of_eq hnQ (by ring))
      rw [hR] at heq
      have h1 : (QuotientGroup.mk (Units.mk0 (1 : ℚ) (by norm_num)) : SqClass) =
          QuotientGroup.mk (Units.mk0 (-797507543735 : ℚ) (by norm_num)) := by
        rw [show (Units.mk0 (1 : ℚ) (by norm_num) : ℚˣ) = 1 from Units.ext rfl, QuotientGroup.mk_one]
        exact congrArg Additive.toMul heq
      have hev := (sqClass_eq_imp_padicValRat_even_iff' (by norm_num : Nat.Prime 5) (by norm_num) (by norm_num) h1).mp (by simp)
      have hv : padicValRat 5 (-797507543735 : ℚ) = 1 := by
        simpa using padicValRat_int_eq_one' (by norm_num : Nat.Prime 5) (a := -797507543735) (b := -159501508747)
          (by norm_num) (by norm_num) (by norm_num)
      rw [hv] at hev; norm_num at hev
    have hβQ : betaHom hnQ Q =
        e 3 • Additive.ofMul (QuotientGroup.mk (Units.mk0 (865 : ℚ) (by norm_num))) +
        e 4 • Additive.ofMul (QuotientGroup.mk (Units.mk0 (399365 : ℚ) (by norm_num))) +
        e 5 • Additive.ofMul (QuotientGroup.mk (Units.mk0 (1357841 : ℚ) (by norm_num))) +
        e 6 • Additive.ofMul (QuotientGroup.mk (Units.mk0 (6701744065 : ℚ) (by norm_num))) := by
      dsimp only [Q]
      simp only [Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        he0, he1, he2, zero_zsmul, zero_add, map_add, map_zsmul,
        E797507543735_betaHom_P4, E797507543735_betaHom_P5,
        E797507543735_betaHom_P6, E797507543735_betaHom_P7]
    have hβ_ne0 : betaHom hnQ Q ≠ 0 := by
      intro h0
      have hβ_odd : ∀ p : ℕ, p.Prime → ∀ x : ℚ, ∀ hx : x ≠ 0,
          betaHom hnQ Q = Additive.ofMul (QuotientGroup.mk (Units.mk0 x hx)) →
          ¬ Even (padicValRat p x) → False := by
        intro p hp x hx hbx hodd
        have h1 : (QuotientGroup.mk (Units.mk0 x hx) : SqClass) =
            QuotientGroup.mk (Units.mk0 (1 : ℚ) (by norm_num)) := by
          have hbx' := congrArg Additive.toMul (hbx.symm.trans h0)
          simpa [show (Units.mk0 (1 : ℚ) (by norm_num) : ℚˣ) = 1 from Units.ext rfl] using hbx'
        exact hodd ((sqClass_eq_imp_padicValRat_even_iff' hp hx (by norm_num) h1).mpr (by simp))
      have hp17 : Nat.Prime 17 := by norm_num
      have hp97 : Nat.Prime 97 := by norm_num
      have hp173 : Nat.Prime 173 := by norm_num
      have hp79873 : Nat.Prime 79873 := by norm_num
      rcases he01 3 with h3 | h3 <;> rcases he01 4 with h4 | h4 <;>
        rcases he01 5 with h5 | h5 <;> rcases he01 6 with h6 | h6
      · exfalso; apply he_ne; ext i; fin_cases i <;> simp [he0, he1, he2, h3, h4, h5, h6]
      · refine hβ_odd 97 hp97 ((6701744065 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp97 (a := 6701744065) (b := 69090145) (by norm_num) (by norm_num) (by norm_num)]; decide)
      · refine hβ_odd 17 hp17 ((1357841 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp17 (a := 1357841) (b := 79873) (by norm_num) (by norm_num) (by norm_num)]; decide)
      · refine hβ_odd 17 hp17 ((1357841 * 6701744065 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp17 (a := 1357841 * 6701744065) (b := 79873 * 6701744065) (by norm_num) (by norm_num) (by norm_num)]; decide)
      · refine hβ_odd 79873 hp79873 ((399365 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp79873 (a := 399365) (b := 5) (by norm_num) (by norm_num) (by norm_num)]; decide)
      · refine hβ_odd 97 hp97 ((399365 * 6701744065 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp97 (a := 399365 * 6701744065) (b := 399365 * 69090145) (by norm_num) (by norm_num) (by norm_num)]; decide)
      · refine hβ_odd 17 hp17 ((399365 * 1357841 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp17 (a := 399365 * 1357841) (b := 399365 * 79873) (by norm_num) (by norm_num) (by norm_num)]; decide)
      · refine hβ_odd 17 hp17 ((399365 * 1357841 * 6701744065 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp17 (a := 399365 * 1357841 * 6701744065) (b := 399365 * 79873 * 6701744065) (by norm_num) (by norm_num) (by norm_num)]; decide)
      · refine hβ_odd 173 hp173 ((865 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp173 (a := 865) (b := 5) (by norm_num) (by norm_num) (by norm_num)]; decide)
      · refine hβ_odd 97 hp97 ((865 * 6701744065 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp97 (a := 865 * 6701744065) (b := 865 * 69090145) (by norm_num) (by norm_num) (by norm_num)]; decide)
      · refine hβ_odd 17 hp17 ((865 * 1357841 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp17 (a := 865 * 1357841) (b := 865 * 79873) (by norm_num) (by norm_num) (by norm_num)]; decide)
      · refine hβ_odd 17 hp17 ((865 * 1357841 * 6701744065 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp17 (a := 865 * 1357841 * 6701744065) (b := 865 * 79873 * 6701744065) (by norm_num) (by norm_num) (by norm_num)]; decide)
      · refine hβ_odd 173 hp173 ((865 * 399365 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp173 (a := 865 * 399365) (b := 5 * 399365) (by norm_num) (by norm_num) (by norm_num)]; decide)
      · refine hβ_odd 97 hp97 ((865 * 399365 * 6701744065 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp97 (a := 865 * 399365 * 6701744065) (b := 865 * 399365 * 69090145) (by norm_num) (by norm_num) (by norm_num)]; decide)
      · refine hβ_odd 17 hp17 ((865 * 399365 * 1357841 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp17 (a := 865 * 399365 * 1357841) (b := 865 * 399365 * 79873) (by norm_num) (by norm_num) (by norm_num)]; decide)
      · refine hβ_odd 17 hp17 ((865 * 399365 * 1357841 * 6701744065 : ℤ) : ℚ) (by norm_num) (by rw [hβQ, h3, h4, h5, h6]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
          (by rw [padicValRat_int_eq_one' hp17 (a := 865 * 399365 * 1357841 * 6701744065) (b := 865 * 399365 * 79873 * 6701744065) (by norm_num) (by norm_num) (by norm_num)]; decide)
    refine ⟨fun h => hβ_ne0 (congrArg Prod.snd h),
            fun h => hα_ne_T0 (congrArg Prod.fst h),
            fun h => hα_ne_T1 (congrArg Prod.fst h),
            fun h => hα_ne_T2 (congrArg Prod.fst h)⟩
  · have hα_prod : ∀ x : ℚ, ∀ hx : x ≠ 0,
        alphaHom hnQ Q = Additive.ofMul (QuotientGroup.mk (Units.mk0 x hx)) →
        (∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ → ¬ Even (padicValRat p₁ x) →
          Even (padicValRat p₂ x) → (p₂ : ℤ) ∣ 797507543735 → ¬ (p₂ : ℤ) ^ 2 ∣ 797507543735 →
          deltaHom hnQ Q ≠ 0 ∧
          deltaHom hnQ Q ≠ deltaHom hnQ (.some 0 0 (En_nonsingular_of_eq hnQ (by ring))) ∧
          deltaHom hnQ Q ≠ deltaHom hnQ (.some 797507543735 0 (En_nonsingular_of_eq hnQ (by ring))) ∧
          deltaHom hnQ Q ≠ deltaHom hnQ (.some (-797507543735) 0 (En_nonsingular_of_eq hnQ (by ring)))) := by
      intro x hx hQx p1 p2 hp1 hp2 h1 h2 h2d h2n
      have hs := sep_by_two_primes' hx hQx hp1 hp2 h1 h2 h2d h2n
      exact ⟨fun h => hs.1 (congrArg Prod.fst h),
             fun h => hs.2.1 (congrArg Prod.fst h),
             fun h => hs.2.2.1 (congrArg Prod.fst h),
             fun h => hs.2.2.2 (congrArg Prod.fst h)⟩
    have hp5 : Nat.Prime 5 := by norm_num
    have hp7 : Nat.Prime 7 := by norm_num
    have hp17 : Nat.Prime 17 := by norm_num
    have hp97 : Nat.Prime 97 := by norm_num
    rcases he01 0 with h0 | h0 <;> rcases he01 1 with h1 | h1 <;> rcases he01 2 with h2 | h2
    · exfalso; exact h13 ⟨h0, h1, h2⟩
    · refine hα_prod ((-865 : ℤ) : ℚ) (by norm_num) (by rw [hαQ, h0, h1, h2]; simp only [zero_zsmul, one_zsmul, zero_add, E797507543735_alphaHom_P3]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        5 7 hp5 hp7 (by rw [padicValRat_int_eq_one' hp5 (a := -865) (b := -173) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by rw [padicValRat_int_zero_of_not_dvd' hp7 (m := -865) (by norm_num)]; exact ⟨0, rfl⟩)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-7747681 : ℤ) : ℚ) (by norm_num) (by rw [hαQ, h0, h1, h2]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E797507543735_alphaHom_P2]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        97 7 hp97 hp7 (by rw [padicValRat_int_eq_one' hp97 (a := -7747681) (b := -79873) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by rw [padicValRat_int_zero_of_not_dvd' hp7 (m := -7747681) (by norm_num)]; exact ⟨0, rfl⟩)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-7747681 * -865 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2]; simp only [zero_zsmul, one_zsmul, zero_add, E797507543735_alphaHom_P2, E797507543735_alphaHom_P3, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        5 7 hp5 hp7 (by rw [padicValRat_int_eq_one' hp5 (a := -7747681 * -865) (b := -7747681 * -173) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by rw [padicValRat_int_zero_of_not_dvd' hp7 (m := -7747681 * -865) (by norm_num)]; exact ⟨0, rfl⟩)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-1174532465 : ℤ) : ℚ) (by norm_num) (by rw [hαQ, h0, h1, h2]; simp only [zero_zsmul, one_zsmul, add_zero, E797507543735_alphaHom_P1]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        5 7 hp5 hp7 (by rw [padicValRat_int_eq_one' hp5 (a := -1174532465) (b := -234906493) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by rw [padicValRat_int_zero_of_not_dvd' hp7 (m := -1174532465) (by norm_num)]; exact ⟨0, rfl⟩)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-1174532465 * -865 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2]; simp only [zero_zsmul, one_zsmul, add_zero, E797507543735_alphaHom_P1, E797507543735_alphaHom_P3, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        17 7 hp17 hp7 (by rw [padicValRat_int_eq_one' hp17 (a := -1174532465 * -865) (b := -69090145 * -865) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by rw [padicValRat_int_zero_of_not_dvd' hp7 (m := -1174532465 * -865) (by norm_num)]; exact ⟨0, rfl⟩)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-1174532465 * -7747681 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2]; simp only [zero_zsmul, one_zsmul, add_zero, E797507543735_alphaHom_P1, E797507543735_alphaHom_P2, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        5 7 hp5 hp7 (by rw [padicValRat_int_eq_one' hp5 (a := -1174532465 * -7747681) (b := -234906493 * -7747681) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by rw [padicValRat_int_zero_of_not_dvd' hp7 (m := -1174532465 * -7747681) (by norm_num)]; exact ⟨0, rfl⟩)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-1174532465 * -7747681 * -865 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2]; simp only [one_zsmul, E797507543735_alphaHom_P1, E797507543735_alphaHom_P2, E797507543735_alphaHom_P3, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        17 7 hp17 hp7 (by rw [padicValRat_int_eq_one' hp17 (a := -1174532465 * -7747681 * -865) (b := -69090145 * -7747681 * -865) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by rw [padicValRat_int_zero_of_not_dvd' hp7 (m := -1174532465 * -7747681 * -865) (by norm_num)]; exact ⟨0, rfl⟩)
        (by norm_num) (by norm_num)

private lemma mwRank_797507543735_ge_seven : 7 ≤ mwRank 797507543735 := by
  have : Module.Finite ℤ ((En (797507543735 : ℚ)).toAffine.Point) :=
    Module.Finite.iff_addGroup_fg.mpr (mordell_weil 797507543735 (by norm_num))
  simpa [mwRank] using E797507543735_linearIndependent.fintype_card_le_finrank

theorem isCongruentNumber_797507543735 : IsCongruentNumber 797507543735 := by
  rw [congruent_iff_exists_non_two_torsion 797507543735 (by norm_num)]
  exact ⟨E797507543735_P1, fun h2 => by
    have h0 : (2 : ℤ) • E797507543735_P1 = 0 := by simpa [two_zsmul] using h2
    have hcoeff := (Fintype.linearIndependent_iff.mp E797507543735_linearIndependent)
      (![2, 0, 0, 0, 0, 0, 0] : Fin 7 → ℤ)
      (by simp [Fin.sum_univ_seven, h0]) 0
    norm_num at hcoeff⟩

/-! ### 2. Primary Upper Bound: `Nat.card (Set.range (alphaHom hnQ)) ≤ 32` -/

private lemma zmod5_not_sq2 : ¬ IsSquare (2 : ZMod 5) := by decide
private lemma zmod5_not_sq3 : ¬ IsSquare (3 : ZMod 5) := by decide

private lemma zmod5_check_159501508747 : ∀ r u v : ZMod 5, r ≠ 0 →
    (r * r) ^ 2 * u ^ 4 = (159501508747 : ZMod 5) ^ 2 * v ^ 4 → u = 0 ∧ v = 0 := by decide

private lemma zmod5_check_add_159501508747 : ∀ r u v : ZMod 5, r ≠ 0 →
    (r * r) ^ 2 * u ^ 4 + (2 * (159501508747 : ZMod 5)) ^ 2 * v ^ 4 = 0 →
    u = 0 ∧ v = 0 := by decide

private lemma not_mem_2 : (2 : ℕ) ∉ ({5, 7, 17, 97, 173, 79873} : Finset ℕ) := by decide
private lemma not_mem_5 : (5 : ℕ) ∉ ({7, 17, 97, 173, 79873} : Finset ℕ) := by decide
private lemma not_mem_7 : (7 : ℕ) ∉ ({17, 97, 173, 79873} : Finset ℕ) := by decide
private lemma not_mem_17 : (17 : ℕ) ∉ ({97, 173, 79873} : Finset ℕ) := by decide
private lemma not_mem_97 : (97 : ℕ) ∉ ({173, 79873} : Finset ℕ) := by decide
private lemma not_mem_173 : (173 : ℕ) ∉ ({79873} : Finset ℕ) := by decide

private lemma ite_neg_one_eq_pow (b : Prop) [Decidable b] :
    (if b then (-1 : ℤ) else 1) = (-1) ^ (if b then 1 else 0) := by split_ifs <;> rfl

private lemma zmod5_legendre_of_dvd_159501508747 {d0 : ℕ} (hd0 : d0 ∣ 159501508747) :
    let e := (if 7 ∣ d0 then 1 else 0) + (if 17 ∣ d0 then 1 else 0) +
      (if 97 ∣ d0 then 1 else 0) + (if 173 ∣ d0 then 1 else 0) + (if 79873 ∣ d0 then 1 else 0)
    (Even e → IsSquare (d0 : ZMod 5)) ∧ (Odd e → ¬ IsSquare (d0 : ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let S : Finset ℕ := {7, 17, 97, 173, 79873}
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hprod : ∏ p ∈ S, p = 159501508747 := by norm_num [S]
  have hd_eq := dvd_prod_primes_eq hS (hprod ▸ hd0)
  have hnsq : ∀ (p : ℕ), ((p : ℤ) : ZMod 5) = 2 ∨ ((p : ℤ) : ZMod 5) = 3 →
      legendreSym 5 (p : ℤ) = -1 := by
    intro p hp
    have hp0 : ((p : ℤ) : ZMod 5) ≠ 0 := by
      rcases hp with h | h <;> rw [h]
      · exact fun h0 => by have := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 5).mp h0; norm_num at this
      · exact fun h0 => by have := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 5).mp h0; norm_num at this
    rcases legendreSym.eq_one_or_neg_one 5 hp0 with h | h
    · exfalso; have hsq : IsSquare ((p : ℤ) : ZMod 5) := (legendreSym.eq_one_iff 5 hp0).mp h
      rcases hp with h2 | h2
      · rw [h2] at hsq; exact zmod5_not_sq2 hsq
      · rw [h2] at hsq; exact zmod5_not_sq3 hsq
    · exact h
  have hleg7 : legendreSym 5 (7 : ℤ) = -1 := hnsq 7 (Or.inl rfl)
  have hleg17 : legendreSym 5 (17 : ℤ) = -1 := hnsq 17 (Or.inl rfl)
  have hleg97 : legendreSym 5 (97 : ℤ) = -1 := hnsq 97 (Or.inl rfl)
  have hleg173 : legendreSym 5 (173 : ℤ) = -1 := hnsq 173 (Or.inr rfl)
  have hleg79873 : legendreSym 5 (79873 : ℤ) = -1 := hnsq 79873 (Or.inr rfl)
  have hd_leg : legendreSym 5 (d0 : ℤ) =
      (if 7 ∣ d0 then -1 else 1) * (if 17 ∣ d0 then -1 else 1) *
      (if 97 ∣ d0 then -1 else 1) * (if 173 ∣ d0 then -1 else 1) *
      (if 79873 ∣ d0 then -1 else 1) := by
    conv_lhs => rw [hd_eq]
    have h₁ : (7 : ℕ) ∉ ({17, 97, 173, 79873} : Finset ℕ) := by norm_num [Finset.mem_insert, Finset.mem_singleton]
    have h₂ : (17 : ℕ) ∉ ({97, 173, 79873} : Finset ℕ) := by norm_num [Finset.mem_insert, Finset.mem_singleton]
    have h₃ : (97 : ℕ) ∉ ({173, 79873} : Finset ℕ) := by norm_num [Finset.mem_insert, Finset.mem_singleton]
    have h₄ : (173 : ℕ) ∉ ({79873} : Finset ℕ) := by norm_num [Finset.mem_insert, Finset.mem_singleton]
    simp only [S, Finset.prod_insert h₁, Finset.prod_insert h₂, Finset.prod_insert h₃, Finset.prod_insert h₄, Finset.prod_singleton, Nat.cast_mul, legendreSym.mul]
    have hl : ∀ (b : Prop) [Decidable b] (p : ℕ),
        legendreSym 5 ((if b then p else 1 : ℕ) : ℤ) = if b then legendreSym 5 (p : ℤ) else 1 := by
      intro b _ p; split_ifs <;> simp
    rw [hl, hl, hl, hl, hl]
    simp only [Nat.cast_ofNat, hleg7, hleg17, hleg97, hleg173, hleg79873]
    ring
  have hd0_ne : ((d0 : ℤ) : ZMod 5) ≠ 0 := by
    intro h0
    have h5d : 5 ∣ d0 := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (d0 : ℤ) 5).mp (by simpa using h0))
    have : 5 ∣ 159501508747 := dvd_trans h5d hd0
    norm_num at this
  have hd_pow : legendreSym 5 (d0 : ℤ) = (-1 : ℤ) ^ ((if 7 ∣ d0 then 1 else 0) +
      (if 17 ∣ d0 then 1 else 0) + (if 97 ∣ d0 then 1 else 0) +
      (if 173 ∣ d0 then 1 else 0) + (if 79873 ∣ d0 then 1 else 0)) := by
    rw [hd_leg, ite_neg_one_eq_pow, ite_neg_one_eq_pow, ite_neg_one_eq_pow, ite_neg_one_eq_pow,
      ite_neg_one_eq_pow, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  constructor
  · rintro ⟨k, hk⟩
    rw [← show legendreSym 5 (d0 : ℤ) = 1 ↔ IsSquare (d0 : ZMod 5) from by
      simpa using legendreSym.eq_one_iff 5 hd0_ne, hd_pow, hk, ← two_mul, pow_mul]
    norm_num
  · rintro ⟨k, hk⟩
    rw [← show legendreSym 5 (d0 : ℤ) = 1 ↔ IsSquare (d0 : ZMod 5) from by
      simpa using legendreSym.eq_one_iff 5 hd0_ne, hd_pow, hk, pow_add, pow_mul]
    norm_num

private lemma zmod5_not_isSquare_mul {a b : ZMod 5}
    (ha0 : a ≠ 0) (ha : IsSquare a) (hb : ¬ IsSquare b) : ¬ IsSquare (a * b) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro ⟨z, hz⟩; apply hb
  obtain ⟨u, hu⟩ := ha
  have hu0 : u ≠ 0 := by intro h; apply ha0; rw [hu, h, mul_zero]
  refine ⟨z * u⁻¹, ?_⟩
  calc b = (a * b) * a⁻¹ := by rw [mul_comm a b, mul_assoc, mul_inv_cancel₀ ha0, mul_one]
    _ = (z * z) * (u * u)⁻¹ := by rw [hz, hu]
    _ = (z * u⁻¹) * (z * u⁻¹) := by rw [mul_inv_rev]; ring

private lemma no_primitive_sol_primary_797507543735_mod8
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    {d c : ℕ} (hdc : (d : ℤ) * (c : ℤ) = 797507543735 ^ 2)
    (hd_mod8 : d % 8 = 3 ∨ d % 8 = 5)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = s * (d : ℤ) * U ^ 4 - s * (c : ℤ) * V ^ 4) : False := by
  have hsq8 : ∀ x : ℤ, x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    intro x; rw [pow_two, Int.mul_emod]
    have hr : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
        x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases hr with h | h | h | h | h | h | h | h <;> simp [h]
  have hsq16 : ∀ x : ℤ, x ^ 2 % 16 = 0 ∨ x ^ 2 % 16 = 1 ∨ x ^ 2 % 16 = 4 ∨ x ^ 2 % 16 = 9 := by
    intro x; rw [pow_two, Int.mul_emod]
    have hr : x % 16 = 0 ∨ x % 16 = 1 ∨ x % 16 = 2 ∨ x % 16 = 3 ∨
        x % 16 = 4 ∨ x % 16 = 5 ∨ x % 16 = 6 ∨ x % 16 = 7 ∨
        x % 16 = 8 ∨ x % 16 = 9 ∨ x % 16 = 10 ∨ x % 16 = 11 ∨
        x % 16 = 12 ∨ x % 16 = 13 ∨ x % 16 = 14 ∨ x % 16 = 15 := by omega
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  have hfour16 : ∀ x : ℤ, x % 2 = 1 → x ^ 4 % 16 = 1 := by
    intro x hx
    have hpow : x ^ 4 % 16 = ((x ^ 2 % 16) * (x ^ 2 % 16)) % 16 := by
      rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring, Int.mul_emod]
    have hodd : x ^ 2 % 16 = 1 ∨ x ^ 2 % 16 = 9 := by
      have := hsq16 x
      have hx2 : x ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hx]; norm_num
      omega
    rcases hodd with h | h <;> simp [hpow, h]
  have hdc16 : ((d : ℤ) * (c : ℤ)) % 16 = 1 := by rw [hdc]; norm_num
  have hdc8 : ((d : ℤ) * (c : ℤ)) % 8 = 1 := by omega
  have hc_mod8 : (c : ℤ) % 8 = (d : ℤ) % 8 := by
    have hdm : (d : ℤ) % 8 = 3 ∨ (d : ℤ) % 8 = 5 := by exact_mod_cast hd_mod8
    have hcm : ((d : ℤ) % 8 * ((c : ℤ) % 8)) % 8 = 1 := by rw [← Int.mul_emod]; exact hdc8
    have hcr : (c : ℤ) % 8 = 0 ∨ (c : ℤ) % 8 = 1 ∨ (c : ℤ) % 8 = 2 ∨ (c : ℤ) % 8 = 3 ∨
        (c : ℤ) % 8 = 4 ∨ (c : ℤ) % 8 = 5 ∨ (c : ℤ) % 8 = 6 ∨ (c : ℤ) % 8 = 7 := by omega
    rcases hdm with hd' | hd' <;> rcases hcm' : hcr with h | h | h | h | h | h | h | h <;>
      simp_all <;> omega
  by_cases hU2 : U % 2 = 0
  · by_cases hV2 : V % 2 = 0
    · have hunit : IsUnit (2 : ℤ) :=
        hcop.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hU2) (Int.dvd_of_emod_eq_zero hV2)
      rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h
    · have hV1 : V % 2 = 1 := by omega
      have hU4 : U ^ 4 % 8 = 0 := by
        obtain ⟨u, rfl⟩ := Int.dvd_of_emod_eq_zero hU2
        rw [show (2 * u) ^ 4 = 8 * (2 * u ^ 4) by ring]; omega
      have hV4 : V ^ 4 % 8 = 1 := by have := hfour16 V hV1; omega
      have hW := hsq8 W
      have hmod := congrArg (· % 8) heq
      rw [Int.sub_emod,
          show (s * (d : ℤ) * U ^ 4) % 8 = ((s % 8) * ((d : ℤ) % 8) * (U ^ 4 % 8)) % 8 by
            simp only [Int.mul_emod, Int.emod_emod],
          show (s * (c : ℤ) * V ^ 4) % 8 = ((s % 8) * ((c : ℤ) % 8) * (V ^ 4 % 8)) % 8 by
            simp only [Int.mul_emod, Int.emod_emod],
          hU4, hV4, hc_mod8] at hmod
      have hdm : (d : ℤ) % 8 = 3 ∨ (d : ℤ) % 8 = 5 := by exact_mod_cast hd_mod8
      rcases hs with rfl | rfl <;> rcases hdm with hd' | hd' <;>
        rcases hW with hW' | hW' | hW' <;> simp only [hd'] at hmod <;> omega
  · have hU1 : U % 2 = 1 := by omega
    by_cases hV2 : V % 2 = 0
    · have hV4 : V ^ 4 % 8 = 0 := by
        obtain ⟨v, rfl⟩ := Int.dvd_of_emod_eq_zero hV2
        rw [show (2 * v) ^ 4 = 8 * (2 * v ^ 4) by ring]; omega
      have hU4 : U ^ 4 % 8 = 1 := by have := hfour16 U hU1; omega
      have hW := hsq8 W
      have hmod := congrArg (· % 8) heq
      rw [Int.sub_emod,
          show (s * (d : ℤ) * U ^ 4) % 8 = ((s % 8) * ((d : ℤ) % 8) * (U ^ 4 % 8)) % 8 by
            simp only [Int.mul_emod, Int.emod_emod],
          show (s * (c : ℤ) * V ^ 4) % 8 = ((s % 8) * ((c : ℤ) % 8) * (V ^ 4 % 8)) % 8 by
            simp only [Int.mul_emod, Int.emod_emod],
          hU4, hV4] at hmod
      have hdm : (d : ℤ) % 8 = 3 ∨ (d : ℤ) % 8 = 5 := by exact_mod_cast hd_mod8
      rcases hs with rfl | rfl <;> rcases hdm with hd' | hd' <;>
        rcases hW with hW' | hW' | hW' <;> simp only [hd'] at hmod <;> omega
    · have hV1 : V % 2 = 1 := by omega
      have hU4 : U ^ 4 % 16 = 1 := hfour16 U hU1
      have hV4 : V ^ 4 % 16 = 1 := hfour16 V hV1
      have hW := hsq16 W
      have hmod := congrArg (· % 16) heq
      have hd16 : (d : ℤ) % 16 = 3 ∨ (d : ℤ) % 16 = 5 ∨ (d : ℤ) % 16 = 11 ∨ (d : ℤ) % 16 = 13 := by
        have hdm : (d : ℤ) % 8 = 3 ∨ (d : ℤ) % 8 = 5 := by exact_mod_cast hd_mod8
        omega
      have hdc16' : ((d : ℤ) % 16 * ((c : ℤ) % 16)) % 16 = 1 := by rw [← Int.mul_emod]; exact hdc16
      have hcr : (c : ℤ) % 16 = 0 ∨ (c : ℤ) % 16 = 1 ∨ (c : ℤ) % 16 = 2 ∨ (c : ℤ) % 16 = 3 ∨
          (c : ℤ) % 16 = 4 ∨ (c : ℤ) % 16 = 5 ∨ (c : ℤ) % 16 = 6 ∨ (c : ℤ) % 16 = 7 ∨
          (c : ℤ) % 16 = 8 ∨ (c : ℤ) % 16 = 9 ∨ (c : ℤ) % 16 = 10 ∨ (c : ℤ) % 16 = 11 ∨
          (c : ℤ) % 16 = 12 ∨ (c : ℤ) % 16 = 13 ∨ (c : ℤ) % 16 = 14 ∨ (c : ℤ) % 16 = 15 := by omega
      rw [Int.sub_emod,
          show (s * (d : ℤ) * U ^ 4) % 16 = ((s % 16) * ((d : ℤ) % 16) * (U ^ 4 % 16)) % 16 by
            simp only [Int.mul_emod, Int.emod_emod],
          show (s * (c : ℤ) * V ^ 4) % 16 = ((s % 16) * ((c : ℤ) % 16) * (V ^ 4 % 16)) % 16 by
            simp only [Int.mul_emod, Int.emod_emod],
          hU4, hV4] at hmod
      rcases hd16 with hd' | hd' | hd' | hd' <;>
        rcases hcr with hc' | hc' | hc' | hc' | hc' | hc' | hc' | hc' |
          hc' | hc' | hc' | hc' | hc' | hc' | hc' | hc' <;>
        simp only [hd', hc'] at hdc16' hmod
      all_goals try (exfalso; norm_num at hdc16')
      all_goals (rcases hs with rfl | rfl <;> rcases hW with hW' | hW' | hW' | hW' <;> omega)

private lemma alphaHom_797507543735_h5_173 {s W U V : ℤ} {d c : ℕ}
    (hs : s = 1 ∨ s = -1) (hd_dvd : d ∣ 797507543735)
    (hdc : (d : ℤ) * (c : ℤ) = (797507543735 : ℤ) ^ 2)
    (hcop : IsCoprime U V) (heq : W ^ 2 = s * (d : ℤ) * U ^ 4 - s * (c : ℤ) * V ^ 4) :
    5 ∣ d ↔ 173 ∣ d := by
  let S : Finset ℕ := {5, 7, 17, 97, 173, 79873}
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hprod : ∏ p ∈ S, p = 797507543735 := by
    simp only [S, Finset.prod_insert not_mem_5, Finset.prod_insert not_mem_7,
      Finset.prod_insert not_mem_17, Finset.prod_insert not_mem_97,
      Finset.prod_insert not_mem_173, Finset.prod_singleton]
    norm_num
  by_contra hne
  have hd_eq := dvd_prod_primes_eq hS (hprod ▸ hd_dvd)
  have hmod8 : d % 8 = 3 ∨ d % 8 = 5 := by
    have hz8 := congrArg (Nat.cast : ℕ → ZMod 8) hd_eq
    simp only [S, Finset.prod_insert not_mem_5, Finset.prod_insert not_mem_7,
      Finset.prod_insert not_mem_17, Finset.prod_insert not_mem_97,
      Finset.prod_insert not_mem_173, Finset.prod_singleton, Nat.cast_mul] at hz8
    have h17m : ((if 17 ∣ d then 17 else 1 : ℕ) : ZMod 8) = 1 := by split_ifs <;> rfl
    have h97m : ((if 97 ∣ d then 97 else 1 : ℕ) : ZMod 8) = 1 := by split_ifs <;> rfl
    have h79873m : ((if 79873 ∣ d then 79873 else 1 : ℕ) : ZMod 8) = 1 := by split_ifs <;> rfl
    rw [h17m, h97m, h79873m, one_mul, mul_one] at hz8
    have hval : d % 8 = (d : ZMod 8).val := (ZMod.val_natCast (n := 8) d).symm
    by_cases h5d : 5 ∣ d <;> by_cases h7d : 7 ∣ d <;> by_cases h173d : 173 ∣ d
    · exfalso; exact hne ⟨fun _ => h173d, fun _ => h5d⟩
    · simp only [h5d, h7d, h173d, ↓reduceIte] at hz8
      rw [hval, hz8]; left; clear!; decide
    · exfalso; exact hne ⟨fun _ => h173d, fun _ => h5d⟩
    · simp only [h5d, h7d, h173d, ↓reduceIte] at hz8
      rw [hval, hz8]; right; clear!; decide
    · simp only [h5d, h7d, h173d, ↓reduceIte] at hz8
      rw [hval, hz8]; left; clear!; decide
    · exfalso; exact hne ⟨fun h => absurd h h5d, fun h => absurd h h173d⟩
    · simp only [h5d, h7d, h173d, ↓reduceIte] at hz8
      rw [hval, hz8]; right; clear!; decide
    · exfalso; exact hne ⟨fun h => absurd h h5d, fun h => absurd h h173d⟩
  exact no_primitive_sol_primary_797507543735_mod8 s hs hdc hmod8 hcop heq

private lemma alphaHom_797507543735_hev_rest_dvd5 {s W U V : ℤ} {d0 c : ℕ}
    (hs : s = 1 ∨ s = -1) (hd_dvd : 5 * d0 ∣ 797507543735)
    (hdc : (5 * d0 : ℤ) * (c : ℤ) = (797507543735 : ℤ) ^ 2)
    (hcop : IsCoprime U V) (heq : W ^ 2 = s * (5 * d0 : ℤ) * U ^ 4 - s * (c : ℤ) * V ^ 4)
    (h173d : 173 ∣ 5 * d0)
    (hodd : Odd ((if 7 ∣ 5 * d0 then 1 else 0) + (if 17 ∣ 5 * d0 then 1 else 0) +
      (if 97 ∣ 5 * d0 then 1 else 0) + (if 79873 ∣ 5 * d0 then 1 else 0))) :
    False := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp97 : Nat.Prime 97 := by norm_num
  have hp173 : Nat.Prime 173 := by norm_num
  have hp79873 : Nat.Prime 79873 := by norm_num
  have hd0_dvd : d0 ∣ 159501508747 := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 5)).mp
    (by simpa [show 5 * 159501508747 = 797507543735 by norm_num] using hd_dvd)
  have h5_ndvd_d0 : ¬ 5 ∣ d0 := fun h => by
    have : 5 ∣ 159501508747 := dvd_trans h hd0_dvd
    norm_num at this
  have hc_eq : (5 : ℤ) ∣ c := by
    have hmul : (5 : ℤ) * ((d0 : ℤ) * (c : ℤ)) = 5 * (5 * 159501508747 ^ 2) := by
      calc (5 : ℤ) * ((d0 : ℤ) * (c : ℤ)) = ((5 * d0 : ℕ) : ℤ) * (c : ℤ) := by push_cast; ring
        _ = 797507543735 ^ 2 := hdc
        _ = 5 * (5 * 159501508747 ^ 2) := by norm_num
    have hdc0 : (d0 : ℤ) * (c : ℤ) = 5 * 159501508747 ^ 2 :=
      mul_left_cancel₀ (by norm_num) hmul
    have hd0_cop : IsCoprime (5 : ℤ) (d0 : ℤ) :=
      (Int.isCoprime_iff_nat_coprime).mpr (by simpa using hp5.coprime_iff_not_dvd.mpr h5_ndvd_d0)
    exact hd0_cop.dvd_of_dvd_mul_left ⟨159501508747 ^ 2, hdc0⟩
  obtain ⟨c0, hc0⟩ := hc_eq
  have hdc0 : (d0 : ℤ) * c0 = 159501508747 ^ 2 := by
    apply mul_left_cancel₀ (by norm_num : (25 : ℤ) ≠ 0)
    calc (25 : ℤ) * ((d0 : ℤ) * c0) = ((5 * d0 : ℕ) : ℤ) * (5 * c0) := by push_cast; ring
      _ = ((5 * d0 : ℕ) : ℤ) * (c : ℤ) := by rw [← hc0]
      _ = 797507543735 ^ 2 := hdc
      _ = 25 * 159501508747 ^ 2 := by norm_num
  have h5W : (5 : ℤ) ∣ W ^ 2 := by
    refine ⟨s * (d0 : ℤ) * U ^ 4 - s * c0 * V ^ 4, ?_⟩
    rw [hc0] at heq; push_cast at heq; linear_combination heq
  obtain ⟨W₁, rfl⟩ := (Nat.prime_iff_prime_int.mp hp5).dvd_of_dvd_pow h5W
  have heq1 : 5 * W₁ ^ 2 = s * (d0 : ℤ) * U ^ 4 - s * c0 * V ^ 4 := by
    apply mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0)
    rw [hc0] at heq; push_cast at heq; linear_combination heq
  have hz := congrArg (Int.cast : ℤ → ZMod 5) heq1
  push_cast at hz
  rw [show (5 : ZMod 5) = 0 from rfl, zero_mul] at hz
  have hs_ne0 : (s : ZMod 5) ≠ 0 := by
    rcases hs with rfl | rfl
    · exact fun h0 => by have := (ZMod.intCast_zmod_eq_zero_iff_dvd 1 5).mp h0; norm_num at this
    · exact fun h0 => by have := (ZMod.intCast_zmod_eq_zero_iff_dvd (-1) 5).mp h0; norm_num at this
  have h1 : (d0 : ZMod 5) * (U : ZMod 5) ^ 4 = (c0 : ZMod 5) * (V : ZMod 5) ^ 4 := by
    have h0 : (s : ZMod 5) * ((d0 : ZMod 5) * (U : ZMod 5) ^ 4 - (c0 : ZMod 5) * (V : ZMod 5) ^ 4) = 0 := by
      linear_combination -hz
    linear_combination (mul_eq_zero.mp h0).resolve_left hs_ne0
  have hc_mod : (d0 : ZMod 5) * (c0 : ZMod 5) = (159501508747 : ZMod 5) ^ 2 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) hdc0
  have hmul : (d0 : ZMod 5) ^ 2 * (U : ZMod 5) ^ 4 = (159501508747 : ZMod 5) ^ 2 * (V : ZMod 5) ^ 4 := by
    calc (d0 : ZMod 5) ^ 2 * (U : ZMod 5) ^ 4
        = (d0 : ZMod 5) * ((d0 : ZMod 5) * (U : ZMod 5) ^ 4) := by ring
      _ = (d0 : ZMod 5) * ((c0 : ZMod 5) * (V : ZMod 5) ^ 4) := by rw [h1]
      _ = ((d0 : ZMod 5) * (c0 : ZMod 5)) * (V : ZMod 5) ^ 4 := by ring
      _ = (159501508747 : ZMod 5) ^ 2 * (V : ZMod 5) ^ 4 := by rw [hc_mod]
  have h7_iff : 7 ∣ 5 * d0 ↔ 7 ∣ d0 := (hp7.coprime_iff_not_dvd.mpr (by norm_num)).dvd_mul_left
  have h17_iff : 17 ∣ 5 * d0 ↔ 17 ∣ d0 := (hp17.coprime_iff_not_dvd.mpr (by norm_num)).dvd_mul_left
  have h97_iff : 97 ∣ 5 * d0 ↔ 97 ∣ d0 := (hp97.coprime_iff_not_dvd.mpr (by norm_num)).dvd_mul_left
  have h173_iff : 173 ∣ 5 * d0 ↔ 173 ∣ d0 := (hp173.coprime_iff_not_dvd.mpr (by norm_num)).dvd_mul_left
  have h79873_iff : 79873 ∣ 5 * d0 ↔ 79873 ∣ d0 := (hp79873.coprime_iff_not_dvd.mpr (by norm_num)).dvd_mul_left
  simp only [h7_iff, h17_iff, h97_iff, h79873_iff] at hodd
  have h173_d0 : 173 ∣ d0 := h173_iff.mp h173d
  have hev_d0 : Even ((if 7 ∣ d0 then 1 else 0) + (if 17 ∣ d0 then 1 else 0) +
      (if 97 ∣ d0 then 1 else 0) + (if 173 ∣ d0 then 1 else 0) + (if 79873 ∣ d0 then 1 else 0)) := by
    rw [if_pos h173_d0]
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩
  have hd0_sq : IsSquare (d0 : ZMod 5) := (zmod5_legendre_of_dvd_159501508747 hd0_dvd).1 hev_d0
  have hd0_ne : (d0 : ZMod 5) ≠ 0 := by
    intro h0
    exact h5_ndvd_d0 (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (d0 : ℤ) 5).mp (by simpa using h0)))
  obtain ⟨r, hr⟩ := hd0_sq
  have hr0 : r ≠ 0 := by intro h; apply hd0_ne; rw [hr, h, mul_zero]
  have hUV := zmod5_check_159501508747 r (U : ZMod 5) (V : ZMod 5) hr0 (by rw [← hr]; exact hmul)
  have h5U : (5 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 5).mp hUV.1
  have h5V : (5 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 5).mp hUV.2
  have hunit : IsUnit (5 : ℤ) := hcop.isUnit_of_dvd' h5U h5V
  rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h

private lemma alphaHom_797507543735_hev_rest_ndvd5 {s W U V : ℤ} {d c : ℕ}
    (hs : s = 1 ∨ s = -1) (hd_dvd : d ∣ 797507543735)
    (hdc : (d : ℤ) * (c : ℤ) = (797507543735 : ℤ) ^ 2)
    (hcop : IsCoprime U V) (heq : W ^ 2 = s * (d : ℤ) * U ^ 4 - s * (c : ℤ) * V ^ 4)
    (h5d : ¬ 5 ∣ d) (h173d : ¬ 173 ∣ d)
    (hodd : Odd ((if 7 ∣ d then 1 else 0) + (if 17 ∣ d then 1 else 0) +
      (if 97 ∣ d then 1 else 0) + (if 79873 ∣ d then 1 else 0))) :
    False := by
  have hp5 : Nat.Prime 5 := by norm_num
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  have hsq_neg1 : IsSquare (-1 : ZMod 5) := ⟨2, rfl⟩
  have hd_dvd0 : d ∣ 159501508747 :=
    (hp5.coprime_iff_not_dvd.mpr h5d).symm.dvd_of_dvd_mul_left
      (by simpa [show 5 * 159501508747 = 797507543735 by norm_num] using hd_dvd)
  have hodd_d : Odd ((if 7 ∣ d then 1 else 0) + (if 17 ∣ d then 1 else 0) +
      (if 97 ∣ d then 1 else 0) + (if 173 ∣ d then 1 else 0) + (if 79873 ∣ d then 1 else 0)) := by
    rw [if_neg h173d, add_zero]; exact hodd
  have hd_nsq : ¬ IsSquare (d : ZMod 5) := (zmod5_legendre_of_dvd_159501508747 hd_dvd0).2 hodd_d
  have hnot_sq_sd : ¬ IsSquare ((s : ZMod 5) * (d : ZMod 5)) := by
    rcases hs with rfl | rfl
    · simpa using hd_nsq
    · exact zmod5_not_isSquare_mul (by norm_num : (-1 : ZMod 5) ≠ 0) hsq_neg1 hd_nsq
  have h25_c : (25 : ℤ) ∣ c := by
    have hd_cop : IsCoprime (25 : ℤ) (d : ℤ) :=
      (Int.isCoprime_iff_nat_coprime).mpr (by
        simpa using (hp5.coprime_iff_not_dvd.mpr h5d).pow_left (n := 2))
    exact hd_cop.dvd_of_dvd_mul_left ⟨159501508747 ^ 2, by rw [hdc]; norm_num⟩
  obtain ⟨c0, hc0⟩ := h25_c
  have hdc0 : (d : ℤ) * c0 = 159501508747 ^ 2 := by
    apply mul_left_cancel₀ (by norm_num : (25 : ℤ) ≠ 0)
    calc (25 : ℤ) * ((d : ℤ) * c0) = (d : ℤ) * (25 * c0) := by ring
      _ = (d : ℤ) * (c : ℤ) := by rw [← hc0]
      _ = 797507543735 ^ 2 := hdc
      _ = 25 * 159501508747 ^ 2 := by norm_num
  have heq' := heq; rw [hc0] at heq'
  have hz1 := congrArg (Int.cast : ℤ → ZMod 5) heq'
  push_cast at hz1
  rw [show (25 : ZMod 5) = 0 from rfl] at hz1
  simp only [zero_mul, mul_zero, sub_zero] at hz1
  have hsol1 := zmod_sq_eq_zero_of_non_square hnot_sq_sd (W : ZMod 5) ((U : ZMod 5) ^ 2)
    (by linear_combination hz1)
  have hU0 : (U : ZMod 5) = 0 :=
    mul_self_eq_zero.mp (by linear_combination hsol1.2 : (U : ZMod 5) * (U : ZMod 5) = 0)
  have h5U : (5 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 5).mp hU0
  have h5W : (5 : ℤ) ∣ W := (ZMod.intCast_zmod_eq_zero_iff_dvd W 5).mp hsol1.1
  obtain ⟨U₁, rfl⟩ := id h5U
  obtain ⟨W₁, rfl⟩ := id h5W
  have heq2 : W₁ ^ 2 = s * (d : ℤ) * 25 * U₁ ^ 4 - s * c0 * V ^ 4 := by
    apply mul_left_cancel₀ (by norm_num : (25 : ℤ) ≠ 0)
    rw [hc0] at heq; linear_combination heq
  have hz2 := congrArg (Int.cast : ℤ → ZMod 5) heq2
  push_cast at hz2
  rw [show (25 : ZMod 5) = 0 from rfl, mul_zero, zero_mul, zero_sub] at hz2
  have hnot_sq_neg_sc0 : ¬ IsSquare ((-1 : ZMod 5) * ((s : ZMod 5) * (c0 : ZMod 5))) := by
    intro ⟨z, hz⟩
    apply hnot_sq_sd
    have hc0_mod : (d : ZMod 5) * (c0 : ZMod 5) = (159501508747 : ZMod 5) ^ 2 := by
      calc (d : ZMod 5) * (c0 : ZMod 5) = ((d : ℤ) * c0 : ℤ) := by push_cast; ring
        _ = ((159501508747 ^ 2 : ℤ) : ZMod 5) := by rw [hdc0]
        _ = (159501508747 : ZMod 5) ^ 2 := by push_cast; ring
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hz
      have hc0_0 : (c0 : ZMod 5) = 0 := by
        have hhs : ((s : ZMod 5) * (c0 : ZMod 5)) = 0 := by linear_combination -hz
        exact (mul_eq_zero.mp hhs).resolve_left (by rcases hs with rfl | rfl <;> norm_num)
      rw [hc0_0, mul_zero] at hc0_mod
      exact absurd hc0_mod.symm (by
        intro h
        have h5 : (5 : ℤ) ∣ (159501508747 : ℤ) ^ 2 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (159501508747 ^ 2) 5).mp (by rw [← h]; push_cast; ring)
        norm_num at h5)
    have hs2 : (s : ZMod 5) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    obtain ⟨k, hk⟩ := hsq_neg1
    refine ⟨(s : ZMod 5) * k * (159501508747 : ZMod 5) * z⁻¹, ?_⟩
    calc (s : ZMod 5) * (d : ZMod 5)
        = ((s : ZMod 5) * (d : ZMod 5)) * ((z * z) * (z * z)⁻¹) := by
          rw [mul_inv_cancel₀ (mul_ne_zero hz0 hz0), mul_one]
      _ = ((s : ZMod 5) ^ 2 * (-1 : ZMod 5) * ((d : ZMod 5) * (c0 : ZMod 5))) * (z * z)⁻¹ := by
          rw [← hz]; ring
      _ = (1 * (k * k) * (159501508747 : ZMod 5) ^ 2) * (z * z)⁻¹ := by
          rw [hs2, ← hk, hc0_mod]
      _ = ((s : ZMod 5) * k * (159501508747 : ZMod 5) * z⁻¹) *
            ((s : ZMod 5) * k * (159501508747 : ZMod 5) * z⁻¹) := by
          calc (1 * (k * k) * (159501508747 : ZMod 5) ^ 2) * (z * z)⁻¹
              = ((s : ZMod 5) ^ 2 * (k * k) * (159501508747 : ZMod 5) ^ 2) * (z * z)⁻¹ := by rw [hs2]
            _ = ((s : ZMod 5) * k * (159501508747 : ZMod 5) * z⁻¹) *
                ((s : ZMod 5) * k * (159501508747 : ZMod 5) * z⁻¹) := by
              rw [mul_inv_rev]; ring
  have hsol2 := zmod_sq_eq_zero_of_non_square hnot_sq_neg_sc0 (W₁ : ZMod 5) ((V : ZMod 5) ^ 2)
    (by linear_combination hz2)
  have hV0 : (V : ZMod 5) = 0 :=
    mul_self_eq_zero.mp (by linear_combination hsol2.2 : (V : ZMod 5) * (V : ZMod 5) = 0)
  have h5V : (5 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 5).mp hV0
  have hunit : IsUnit (5 : ℤ) := hcop.isUnit_of_dvd' ⟨U₁, by ring⟩ h5V
  rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h

private lemma alphaHom_797507543735_hsf : Squarefree (797507543735 : ℕ) := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp97 : Nat.Prime 97 := by norm_num
  have hp173 : Nat.Prime 173 := by norm_num
  have hp79873 : Nat.Prime 79873 := by norm_num
  rw [Nat.squarefree_iff_prime_squarefree]
  intro t ht ht2
  have htd : t ∣ 5 * 7 * 17 * 97 * 173 * 79873 := by
    rw [show 5 * 7 * 17 * 97 * 173 * 79873 = 797507543735 by norm_num]
    exact dvd_trans (dvd_mul_right t t) ht2
  rcases ht.dvd_mul.mp htd with hpre | h79873
  · rcases ht.dvd_mul.mp hpre with hpre2 | h173
    · rcases ht.dvd_mul.mp hpre2 with hpre3 | h97
      · rcases ht.dvd_mul.mp hpre3 with hpre4 | h17
        · rcases ht.dvd_mul.mp hpre4 with h5 | h7
          · rw [(Nat.prime_dvd_prime_iff_eq ht hp5).mp h5] at ht2; norm_num at ht2
          · rw [(Nat.prime_dvd_prime_iff_eq ht hp7).mp h7] at ht2; norm_num at ht2
        · rw [(Nat.prime_dvd_prime_iff_eq ht hp17).mp h17] at ht2; norm_num at ht2
      · rw [(Nat.prime_dvd_prime_iff_eq ht hp97).mp h97] at ht2; norm_num at ht2
    · rw [(Nat.prime_dvd_prime_iff_eq ht hp173).mp h173] at ht2; norm_num at ht2
  · rw [(Nat.prime_dvd_prime_iff_eq ht hp79873).mp h79873] at ht2; norm_num at ht2

private lemma alphaHom_797507543735_hsupp {x y : ℚ}
    (hns : (En (797507543735 : ℚ)).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∀ r : ℕ, r.Prime → r ∉ ({5, 7, 17, 97, 173, 79873} : Finset ℕ) → Even (padicValRat r x) := by
  have hnZ : (797507543735 : ℤ) ≠ 0 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp97 : Nat.Prime 97 := by norm_num
  have hp173 : Nat.Prime 173 := by norm_num
  have hp79873 : Nat.Prime 79873 := by norm_num
  intro r hr hrS
  have hr_ndvd : ¬ (r : ℤ) ∣ 797507543735 := by
    intro hd; apply hrS
    have hdN : r ∣ 5 * 7 * 17 * 97 * 173 * 79873 := by
      rw [show 5 * 7 * 17 * 97 * 173 * 79873 = 797507543735 by norm_num]
      exact Int.natCast_dvd.mp hd
    rcases hr.dvd_mul.mp hdN with hpre | h79873
    · rcases hr.dvd_mul.mp hpre with hpre2 | h173
      · rcases hr.dvd_mul.mp hpre2 with hpre3 | h97
        · rcases hr.dvd_mul.mp hpre3 with hpre4 | h17
          · rcases hr.dvd_mul.mp hpre4 with h5 | h7
            · rw [(Nat.prime_dvd_prime_iff_eq hr hp5).mp h5]; simp
            · rw [(Nat.prime_dvd_prime_iff_eq hr hp7).mp h7]; simp
          · rw [(Nat.prime_dvd_prime_iff_eq hr hp17).mp h17]; simp
        · rw [(Nat.prime_dvd_prime_iff_eq hr hp97).mp h97]; simp
      · rw [(Nat.prime_dvd_prime_iff_eq hr hp173).mp h173]; simp
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp79873).mp h79873]; simp
  exact even_padicValRat_of_En_not_dvd hnZ hr hr_ndvd hx
    ((En_equation_iff 797507543735 x y).mp hns.1)

private lemma alphaHom_797507543735_hev_rest
    {s : ℤ} {d c : ℕ} (hs : s = 1 ∨ s = -1)
    (hd_dvd : d ∣ 797507543735) (hdc : (d : ℤ) * (c : ℤ) = (797507543735 : ℤ) ^ 2)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = s * (d : ℤ) * U ^ 4 - s * (c : ℤ) * V ^ 4)
    (h5_173 : 5 ∣ d ↔ 173 ∣ d) :
    Even ((if 7 ∣ d then 1 else 0) + (if 17 ∣ d then 1 else 0) +
      (if 97 ∣ d then 1 else 0) + (if 79873 ∣ d then 1 else 0)) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  by_cases h5d : 5 ∣ d
  · have h173d := h5_173.mp h5d
    obtain ⟨d0, rfl⟩ := h5d
    exact alphaHom_797507543735_hev_rest_dvd5 hs hd_dvd hdc hcop heq h173d hodd
  · exact alphaHom_797507543735_hev_rest_ndvd5 hs hd_dvd hdc hcop heq h5d
      (fun h => h5d (h5_173.mpr h)) hodd

private lemma alphaHom_797507543735_rules_nonzero_concl (hnQ : (797507543735 : ℚ) ≠ 0)
    {x y : ℚ} (hns : (En (797507543735 : ℚ)).toAffine.Nonsingular x y) (hx : x ≠ 0)
    {d : ℕ}
    (hpar_eq : ∀ q : ℕ, q.Prime →
      (padicParity q (QuotientGroup.mk (Units.mk0 x hx)) = 1 ↔ ¬ q ∣ d))
    (h5_173 : 5 ∣ d ↔ 173 ∣ d)
    (hev_rest : Even ((if 7 ∣ d then 1 else 0) + (if 17 ∣ d then 1 else 0) +
      (if 97 ∣ d then 1 else 0) + (if 79873 ∣ d then 1 else 0))) :
    padicParity 5 (alphaHom hnQ (.some x y hns)).toMul =
      padicParity 173 (alphaHom hnQ (.some x y hns)).toMul ∧
    padicParity 7 (alphaHom hnQ (.some x y hns)).toMul *
      padicParity 17 (alphaHom hnQ (.some x y hns)).toMul *
      padicParity 97 (alphaHom hnQ (.some x y hns)).toMul *
      padicParity 79873 (alphaHom hnQ (.some x y hns)).toMul = 1 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp97 : Nat.Prime 97 := by norm_num
  have hp173 : Nat.Prime 173 := by norm_num
  have hp79873 : Nat.Prime 79873 := by norm_num
  have hax : Units.mk0 (alpha 797507543735 (.some x y hns)) (alpha_ne_zero _ _) =
      Units.mk0 x hx := by ext; exact alpha_some_ne_zero hx hns
  have hpar_alpha : ∀ q : ℕ, q.Prime →
      (padicParity q (alphaHom hnQ (.some x y hns)).toMul = 1 ↔ ¬ q ∣ d) := by
    intro q hq
    rw [show (alphaHom hnQ (.some x y hns)).toMul =
      QuotientGroup.mk (Units.mk0 (alpha 797507543735 (.some x y hns)) (alpha_ne_zero _ _)) from rfl, hax]
    exact hpar_eq q hq
  have hofAdd_ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
    intro h; exact one_ne_zero (congrArg Multiplicative.toAdd h)
  constructor
  · have h5' := hpar_alpha 5 hp5
    have h173' := hpar_alpha 173 hp173
    rcases mul_zmod2_cases' (padicParity 5 (alphaHom hnQ (.some x y hns)).toMul) with e5 | e5 <;>
    rcases mul_zmod2_cases' (padicParity 173 (alphaHom hnQ (.some x y hns)).toMul) with e173 | e173
    · rw [e5, e173]
    · exfalso; simp only [e5, e173] at h5' h173'
      exact hofAdd_ne (h173'.mpr (fun h => h5'.mp trivial (h5_173.mpr h)))
    · exfalso; simp only [e5, e173] at h5' h173'
      exact hofAdd_ne (h5'.mpr (fun h => h173'.mp trivial (h5_173.mp h)))
    · rw [e5, e173]
  · exact mul_zmod2_prod4_eq_one (hpar_alpha 7 hp7) (hpar_alpha 17 hp17)
      (hpar_alpha 97 hp97) (hpar_alpha 79873 hp79873) hev_rest

private lemma alphaHom_797507543735_rules_nonzero (hnQ : (797507543735 : ℚ) ≠ 0)
    {x y : ℚ} (hns : (En (797507543735 : ℚ)).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    padicParity 5 (alphaHom hnQ (.some x y hns)).toMul =
      padicParity 173 (alphaHom hnQ (.some x y hns)).toMul ∧
    padicParity 7 (alphaHom hnQ (.some x y hns)).toMul *
      padicParity 17 (alphaHom hnQ (.some x y hns)).toMul *
      padicParity 97 (alphaHom hnQ (.some x y hns)).toMul *
      padicParity 79873 (alphaHom hnQ (.some x y hns)).toMul = 1 := by
  let S : Finset ℕ := {5, 7, 17, 97, 173, 79873}
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp97 : Nat.Prime 97 := by norm_num
  have hp173 : Nat.Prime 173 := by norm_num
  have hp79873 : Nat.Prime 79873 := by norm_num
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hprod : ∏ p ∈ S, p = 797507543735 := by
    simp only [S, Finset.prod_insert not_mem_5, Finset.prod_insert not_mem_7,
      Finset.prod_insert not_mem_17, Finset.prod_insert not_mem_97,
      Finset.prod_insert not_mem_173, Finset.prod_singleton]
    norm_num
  have hsf_S : Squarefree (∏ p ∈ S, p) := by rw [hprod]; exact alphaHom_797507543735_hsf
  have hdvd_n : ((∏ p ∈ S, p : ℕ) : ℤ) ∣ (797507543735 : ℤ) ^ 2 := by
    rw [hprod]; exact ⟨797507543735, by norm_num⟩
  have hsupp : ∀ r : ℕ, r.Prime → r ∉ S → Even (padicValRat r x) :=
    alphaHom_797507543735_hsupp hns hx
  obtain ⟨s, d, c, hs, hd_pos, hd_dvd, hdc, hd_iff, W, U, V, hcop, heq⟩ :=
    primary_signed_sqClass_int_equation hS hsf_S hdvd_n
      hx ((En_equation_iff 797507543735 x y).mp hns.1) hsupp
  rw [hprod] at hd_dvd
  have hpar_eq : ∀ q : ℕ, q.Prime →
      (padicParity q (QuotientGroup.mk (Units.mk0 x hx)) = 1 ↔ ¬ q ∣ d) := by
    intro q hq
    rw [padicParity_mk_eq_one_iff hq, Units.val_mk0, hd_iff q hq, not_not]
  have h5_173 : 5 ∣ d ↔ 173 ∣ d :=
    alphaHom_797507543735_h5_173 hs hd_dvd hdc hcop heq
  have hev_rest := alphaHom_797507543735_hev_rest hs hd_dvd hdc hcop heq h5_173
  exact alphaHom_797507543735_rules_nonzero_concl hnQ hns hx hpar_eq h5_173 hev_rest

private lemma alphaHom_797507543735_rules (hnQ : (797507543735 : ℚ) ≠ 0) :
    ∀ P : (En (797507543735 : ℚ)).toAffine.Point,
      padicParity 5 (alphaHom hnQ P).toMul =
        padicParity 173 (alphaHom hnQ P).toMul ∧
      padicParity 7 (alphaHom hnQ P).toMul *
        padicParity 17 (alphaHom hnQ P).toMul *
        padicParity 97 (alphaHom hnQ P).toMul *
        padicParity 79873 (alphaHom hnQ P).toMul = 1 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp97 : Nat.Prime 97 := by norm_num
  have hp173 : Nat.Prime 173 := by norm_num
  have hp79873 : Nat.Prime 79873 := by norm_num
  intro P
  · rcases P with _ | ⟨x, y, hns⟩
    · rw [show (Affine.Point.zero : (En (797507543735 : ℚ)).toAffine.Point) = 0 from rfl, map_zero]
      rw [show (Additive.toMul (0 : Additive SqClass)) = 1 from rfl]
      simp only [map_one, mul_one, and_self]
    · by_cases hx : x = 0
      · subst hx
        have hax : Units.mk0 (alpha 797507543735 (.some 0 y hns)) (alpha_ne_zero _ _) =
            Units.mk0 (-1 : ℚ) (by norm_num) := by ext; exact alpha_some_zero _ y hns
        have ha0 : (alphaHom hnQ (.some 0 y hns)).toMul =
            QuotientGroup.mk (Units.mk0 (-1 : ℚ) (by norm_num)) := by
          rw [show (alphaHom hnQ (.some 0 y hns)).toMul =
            QuotientGroup.mk (Units.mk0 (alpha 797507543735 (.some 0 y hns)) (alpha_ne_zero _ _)) from rfl, hax]
        have hpar_neg1 : ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ∣ -1 →
            padicParity q (alphaHom hnQ (.some 0 y hns)).toMul = 1 := by
          intro q hq hnd; rw [ha0]
          simpa using padicParity_int_eq_one_of_not_dvd' hq (m := -1) (by norm_num) hnd
        have h5' := hpar_neg1 5 hp5 (by norm_num)
        have h173' := hpar_neg1 173 hp173 (by norm_num)
        have h7' := hpar_neg1 7 hp7 (by norm_num)
        have h17' := hpar_neg1 17 hp17 (by norm_num)
        have h97' := hpar_neg1 97 hp97 (by norm_num)
        have h79873' := hpar_neg1 79873 hp79873 (by norm_num)
        refine ⟨h5'.trans h173'.symm, ?_⟩
        rw [h7', h17', h97', one_mul, one_mul, one_mul, h79873']
      · exact alphaHom_797507543735_rules_nonzero hnQ hns hx

private lemma card_range_alphaHom_797507543735_le_32 :
    Nat.card (Set.range (alphaHom (by norm_num : (797507543735 : ℚ) ≠ 0))) ≤ 32 := by
  have hnZ : (797507543735 : ℤ) ≠ 0 := by norm_num
  have hnQ : (797507543735 : ℚ) ≠ 0 := by norm_num
  let S : Finset ℕ := {5, 7, 17, 97, 173, 79873}
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp97 : Nat.Prime 97 := by norm_num
  have hp173 : Nat.Prime 173 := by norm_num
  have hp79873 : Nat.Prime 79873 := by norm_num
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

  have hprod : ∏ p ∈ S, p = 797507543735 := by
    simp only [S, Finset.prod_insert not_mem_5, Finset.prod_insert not_mem_7, Finset.prod_insert not_mem_17, Finset.prod_insert not_mem_97, Finset.prod_insert not_mem_173, Finset.prod_singleton]
    norm_num
  have hP_rules := alphaHom_797507543735_rules hnQ
  let u : Set.range (alphaHom hnQ) → ℚˣ :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose
  have hu : ∀ y, QuotientGroup.mk (u y) = y.1.toMul :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose_spec
  let f : Set.range (alphaHom hnQ) → Bool × Bool × Bool × Bool × Bool :=
    fun y => (decide (0 < (u y : ℚ)),
              decide (padicParity 5 (QuotientGroup.mk (u y)) = 1),
              decide (padicParity 7 (QuotientGroup.mk (u y)) = 1),
              decide (padicParity 17 (QuotientGroup.mk (u y)) = 1),
              decide (padicParity 97 (QuotientGroup.mk (u y)) = 1))
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    have hsgn : decide (0 < (u y₁ : ℚ)) = decide (0 < (u y₂ : ℚ)) := congrArg Prod.fst h
    have hpar5 := mul_zmod2_eq_of_decide_eq' _ _ (congrArg (fun x => x.2.1) h)
    have hpar7 := mul_zmod2_eq_of_decide_eq' _ _ (congrArg (fun x => x.2.2.1) h)
    have hpar17 := mul_zmod2_eq_of_decide_eq' _ _ (congrArg (fun x => x.2.2.2.1) h)
    have hpar97 := mul_zmod2_eq_of_decide_eq' _ _ (congrArg (fun x => x.2.2.2.2) h)
    have hr_y : ∀ y : Set.range (alphaHom hnQ),
        padicParity 173 (QuotientGroup.mk (u y)) = padicParity 5 (QuotientGroup.mk (u y)) ∧
        padicParity 7 (QuotientGroup.mk (u y)) * padicParity 17 (QuotientGroup.mk (u y)) *
        padicParity 97 (QuotientGroup.mk (u y)) * padicParity 79873 (QuotientGroup.mk (u y)) = 1 := by
      intro y; obtain ⟨P, hP⟩ := y.2; have hr := hP_rules P; rw [hu y, ← hP]; exact ⟨hr.1.symm, hr.2⟩
    have hpar173 : padicParity 173 (QuotientGroup.mk (u y₁)) =
        padicParity 173 (QuotientGroup.mk (u y₂)) := by
      rw [(hr_y y₁).1, (hr_y y₂).1, hpar5]
    have hpar79873 : padicParity 79873 (QuotientGroup.mk (u y₁)) =
        padicParity 79873 (QuotientGroup.mk (u y₂)) := by
      have h1 := (hr_y y₁).2; have h2 := (hr_y y₂).2
      rw [hpar7, hpar17, hpar97] at h1
      have h12 : (padicParity 7 (QuotientGroup.mk (u y₂)) * padicParity 17 (QuotientGroup.mk (u y₂)) *
          padicParity 97 (QuotientGroup.mk (u y₂))) * padicParity 79873 (QuotientGroup.mk (u y₁)) =
          (padicParity 7 (QuotientGroup.mk (u y₂)) * padicParity 17 (QuotientGroup.mk (u y₂)) *
          padicParity 97 (QuotientGroup.mk (u y₂))) * padicParity 79873 (QuotientGroup.mk (u y₂)) :=
        h1.trans h2.symm
      exact mul_left_cancel h12
    let v : ℚˣ := (u y₁)⁻¹ * u y₂
    have hv_pos : 0 < (v : ℚ) := by
      have hu1_ne : (u y₁ : ℚ) ≠ 0 := (u y₁).ne_zero
      have hu2_ne : (u y₂ : ℚ) ≠ 0 := (u y₂).ne_zero
      rw [show (v : ℚ) = (u y₁ : ℚ)⁻¹ * (u y₂ : ℚ) by simp [v]]
      by_cases h1 : 0 < (u y₁ : ℚ)
      · have h2 : 0 < (u y₂ : ℚ) := by
          have : decide (0 < (u y₂ : ℚ)) = true := hsgn.symm.trans (decide_eq_true h1)
          simpa using this
        exact mul_pos (inv_pos.mpr h1) h2
      · have h1neg : (u y₁ : ℚ) < 0 := lt_of_le_of_ne (le_of_not_gt h1) hu1_ne
        have h2not : ¬ 0 < (u y₂ : ℚ) := by
          have : decide (0 < (u y₂ : ℚ)) = false := hsgn.symm.trans (decide_eq_false h1)
          simpa using this
        have h2neg : (u y₂ : ℚ) < 0 := lt_of_le_of_ne (le_of_not_gt h2not) hu2_ne
        exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr h1neg) h2neg
    have hv_even : ∀ r : ℕ, r.Prime → Even (padicValRat r (v : ℚ)) := by
      intro r hr
      rw [← padicParity_mk_eq_one_iff hr]
      have hmul : padicParity r (QuotientGroup.mk v) =
          (padicParity r (QuotientGroup.mk (u y₁)))⁻¹ * padicParity r (QuotientGroup.mk (u y₂)) := by
        rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv]
      rw [hmul]
      by_cases hr5 : r = 5
      · subst hr5; rw [hpar5, inv_mul_cancel]
      · by_cases hr7 : r = 7
        · subst hr7; rw [hpar7, inv_mul_cancel]
        · by_cases hr17 : r = 17
          · subst hr17; rw [hpar17, inv_mul_cancel]
          · by_cases hr97 : r = 97
            · subst hr97; rw [hpar97, inv_mul_cancel]
            · by_cases hr173 : r = 173
              · subst hr173; rw [hpar173, inv_mul_cancel]
              · by_cases hr79873 : r = 79873
                · subst hr79873; rw [hpar79873, inv_mul_cancel]
                · obtain ⟨P₁, hP₁⟩ := y₁.2; obtain ⟨P₂, hP₂⟩ := y₂.2
                  have hr_ndvd : ¬ (r : ℤ) ∣ 797507543735 := by
                    intro hd
                    have hdN : r ∣ 5 * 7 * 17 * 97 * 173 * 79873 := by
                      rw [show 5 * 7 * 17 * 97 * 173 * 79873 = 797507543735 by norm_num]
                      exact Int.natCast_dvd.mp hd
                    rcases hr.dvd_mul.mp hdN with hpre | h79873
                    · rcases hr.dvd_mul.mp hpre with hpre2 | h173
                      · rcases hr.dvd_mul.mp hpre2 with hpre3 | h97
                        · rcases hr.dvd_mul.mp hpre3 with hpre4 | h17
                          · rcases hr.dvd_mul.mp hpre4 with h5 | h7
                            · exact hr5 ((Nat.prime_dvd_prime_iff_eq hr hp5).mp h5)
                            · exact hr7 ((Nat.prime_dvd_prime_iff_eq hr hp7).mp h7)
                          · exact hr17 ((Nat.prime_dvd_prime_iff_eq hr hp17).mp h17)
                        · exact hr97 ((Nat.prime_dvd_prime_iff_eq hr hp97).mp h97)
                      · exact hr173 ((Nat.prime_dvd_prime_iff_eq hr hp173).mp h173)
                    · exact hr79873 ((Nat.prime_dvd_prime_iff_eq hr hp79873).mp h79873)
                  have hpar_P : ∀ P : (En (797507543735 : ℚ)).toAffine.Point,
                      padicParity r (alphaHom hnQ P).toMul = 1 := by
                    intro P
                    change padicParity r (QuotientGroup.mk _) = 1
                    rw [padicParity_mk_eq_one_iff hr, Units.val_mk0]
                    rcases P with _ | ⟨x, y, hns⟩
                    · rw [show (Affine.Point.zero : (En (797507543735 : ℚ)).toAffine.Point) = 0 from rfl,
                          alpha_zero]; simp
                    · by_cases hx : x = 0
                      · subst hx; rw [alpha_some_zero]; simp
                      · rw [alpha_some_ne_zero hx hns]
                        exact even_padicValRat_of_En_not_dvd hnZ hr hr_ndvd hx
                          ((En_equation_iff 797507543735 x y).mp hns.1)
                  have h1 := hpar_P P₁; have h2 := hpar_P P₂
                  rw [hP₁, ← hu y₁] at h1; rw [hP₂, ← hu y₂] at h2
                  rw [h1, h2, inv_one, mul_one]
    have hv1 : QuotientGroup.mk v = (1 : SqClass) := sqClass_eq_one_of_pos_even' hv_pos hv_even
    have hu_eq : (QuotientGroup.mk (u y₁) : SqClass) = QuotientGroup.mk (u y₂) := by
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hv1
      exact eq_of_inv_mul_eq_one hv1
    ext1
    exact Additive.toMul.injective ((hu y₁).symm.trans (hu_eq.trans (hu y₂)))
  calc Nat.card (Set.range (alphaHom hnQ))
      ≤ Nat.card (Bool × Bool × Bool × Bool × Bool) := Nat.card_le_card_of_injective f hf
    _ = 32 := by norm_num [Nat.card_prod]

/-! ### 3. Dual Upper Bound: `Nat.card (Set.range (alphaDualHom hnQ)) ≤ 16` -/

private lemma zmod7_not_sq3 : ¬ IsSquare (3 : ZMod 7) := by decide
private lemma zmod7_not_sq5 : ¬ IsSquare (5 : ZMod 7) := by decide
private lemma zmod7_not_sq6 : ¬ IsSquare (6 : ZMod 7) := by decide

private lemma zmod7_legendre_of_dvd_227859298210 {d : ℕ} (hd : d ∣ 227859298210) :
    let e := (if 5 ∣ d then 1 else 0) + (if 17 ∣ d then 1 else 0) +
      (if 97 ∣ d then 1 else 0) + (if 173 ∣ d then 1 else 0) + (if 79873 ∣ d then 1 else 0)
    (Even e → IsSquare (d : ZMod 7)) ∧ (Odd e → ¬ IsSquare (d : ZMod 7)) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let S : Finset ℕ := {2, 5, 17, 97, 173, 79873}
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hprod : ∏ p ∈ S, p = 227859298210 := by decide
  have hd_eq := dvd_prod_primes_eq hS (hprod ▸ hd)
  have h2_sq : IsSquare (2 : ZMod 7) := ⟨3, rfl⟩
  have hleg2 : legendreSym 7 (2 : ℤ) = 1 :=
    (legendreSym.eq_one_iff 7 (by intro h; have := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 7).mp h; norm_num at this)).mpr h2_sq
  have hnsq : ∀ (p : ℕ), ((p : ℤ) : ZMod 7) = 3 ∨ ((p : ℤ) : ZMod 7) = 5 ∨ ((p : ℤ) : ZMod 7) = 6 →
      legendreSym 7 (p : ℤ) = -1 := by
    intro p hp
    have hp0 : ((p : ℤ) : ZMod 7) ≠ 0 := by
      rcases hp with h | h | h <;> rw [h]
      · exact fun h0 => by have := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 7).mp h0; norm_num at this
      · exact fun h0 => by have := (ZMod.intCast_zmod_eq_zero_iff_dvd 5 7).mp h0; norm_num at this
      · exact fun h0 => by have := (ZMod.intCast_zmod_eq_zero_iff_dvd 6 7).mp h0; norm_num at this
    rcases legendreSym.eq_one_or_neg_one 7 hp0 with h | h
    · exfalso; have hsq : IsSquare ((p : ℤ) : ZMod 7) := (legendreSym.eq_one_iff 7 hp0).mp h
      rcases hp with h2 | h2 | h2
      · rw [h2] at hsq; exact zmod7_not_sq3 hsq
      · rw [h2] at hsq; exact zmod7_not_sq5 hsq
      · rw [h2] at hsq; exact zmod7_not_sq6 hsq
    · exact h
  have hleg5 : legendreSym 7 (5 : ℤ) = -1 := hnsq 5 (Or.inr (Or.inl rfl))
  have hleg17 : legendreSym 7 (17 : ℤ) = -1 := hnsq 17 (Or.inl rfl)
  have hleg97 : legendreSym 7 (97 : ℤ) = -1 := hnsq 97 (Or.inr (Or.inr rfl))
  have hleg173 : legendreSym 7 (173 : ℤ) = -1 := hnsq 173 (Or.inr (Or.inl rfl))
  have hleg79873 : legendreSym 7 (79873 : ℤ) = -1 := hnsq 79873 (Or.inl rfl)
  have hd_leg : legendreSym 7 (d : ℤ) =
      (if 5 ∣ d then -1 else 1) * (if 17 ∣ d then -1 else 1) *
      (if 97 ∣ d then -1 else 1) * (if 173 ∣ d then -1 else 1) *
      (if 79873 ∣ d then -1 else 1) := by
    conv_lhs => rw [hd_eq]
    simp only [S, Finset.prod_insert (by decide : 2 ∉ ({5, 17, 97, 173, 79873} : Finset ℕ)),
      Finset.prod_insert (by decide : 5 ∉ ({17, 97, 173, 79873} : Finset ℕ)),
      Finset.prod_insert (by decide : 17 ∉ ({97, 173, 79873} : Finset ℕ)),
      Finset.prod_insert (by decide : 97 ∉ ({173, 79873} : Finset ℕ)),
      Finset.prod_insert (by decide : 173 ∉ ({79873} : Finset ℕ)),
      Finset.prod_singleton, Nat.cast_mul, legendreSym.mul]
    have hl : ∀ (b : Prop) [Decidable b] (p : ℕ),
        legendreSym 7 ((if b then p else 1 : ℕ) : ℤ) = if b then legendreSym 7 (p : ℤ) else 1 := by
      intro b _ p; split_ifs <;> simp
    rw [hl, hl, hl, hl, hl, hl]
    simp only [Nat.cast_ofNat, hleg2, hleg5, hleg17, hleg97, hleg173, hleg79873, ite_self]
    ring
  have hd_ne : ((d : ℤ) : ZMod 7) ≠ 0 := by
    intro h0
    have h7d : 7 ∣ d := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (d : ℤ) 7).mp (by simpa using h0))
    have : 7 ∣ 227859298210 := dvd_trans h7d hd
    norm_num at this
  have hd_pow : legendreSym 7 (d : ℤ) = (-1 : ℤ) ^ ((if 5 ∣ d then 1 else 0) +
      (if 17 ∣ d then 1 else 0) + (if 97 ∣ d then 1 else 0) +
      (if 173 ∣ d then 1 else 0) + (if 79873 ∣ d then 1 else 0)) := by
    rw [hd_leg, ite_neg_one_eq_pow, ite_neg_one_eq_pow, ite_neg_one_eq_pow, ite_neg_one_eq_pow,
      ite_neg_one_eq_pow, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  constructor
  · rintro ⟨k, hk⟩
    rw [← show legendreSym 7 (d : ℤ) = 1 ↔ IsSquare (d : ZMod 7) from by
      simpa using legendreSym.eq_one_iff 7 hd_ne, hd_pow, hk, ← two_mul, pow_mul]
    norm_num
  · rintro ⟨k, hk⟩
    rw [← show legendreSym 7 (d : ℤ) = 1 ↔ IsSquare (d : ZMod 7) from by
      simpa using legendreSym.eq_one_iff 7 hd_ne, hd_pow, hk, pow_add, pow_mul]
    norm_num

private lemma zmod5_legendre_of_dvd_319003017494 {d0 : ℕ} (hd0 : d0 ∣ 319003017494) :
    let e := (if 2 ∣ d0 then 1 else 0) + (if 7 ∣ d0 then 1 else 0) +
      (if 17 ∣ d0 then 1 else 0) + (if 97 ∣ d0 then 1 else 0) +
      (if 173 ∣ d0 then 1 else 0) + (if 79873 ∣ d0 then 1 else 0)
    (Even e → IsSquare (d0 : ZMod 5)) ∧ (Odd e → ¬ IsSquare (d0 : ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let S : Finset ℕ := {2, 7, 17, 97, 173, 79873}
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hprod : ∏ p ∈ S, p = 319003017494 := by
    simp only [S, Finset.prod_insert (by decide : 2 ∉ ({7, 17, 97, 173, 79873} : Finset ℕ)),
      Finset.prod_insert (by decide : 7 ∉ ({17, 97, 173, 79873} : Finset ℕ)),
      Finset.prod_insert (by decide : 17 ∉ ({97, 173, 79873} : Finset ℕ)),
      Finset.prod_insert (by decide : 97 ∉ ({173, 79873} : Finset ℕ)),
      Finset.prod_insert (by decide : 173 ∉ ({79873} : Finset ℕ)),
      Finset.prod_singleton]
    norm_num
  have hd_eq := dvd_prod_primes_eq hS (hprod ▸ hd0)
  have hnsq : ∀ (p : ℕ), ((p : ℤ) : ZMod 5) = 2 ∨ ((p : ℤ) : ZMod 5) = 3 →
      legendreSym 5 (p : ℤ) = -1 := by
    intro p hp
    have hp0 : ((p : ℤ) : ZMod 5) ≠ 0 := by
      rcases hp with h | h <;> rw [h]
      · exact fun h0 => by have := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 5).mp h0; norm_num at this
      · exact fun h0 => by have := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 5).mp h0; norm_num at this
    rcases legendreSym.eq_one_or_neg_one 5 hp0 with h | h
    · exfalso; have hsq : IsSquare ((p : ℤ) : ZMod 5) := (legendreSym.eq_one_iff 5 hp0).mp h
      rcases hp with h2 | h2
      · rw [h2] at hsq; exact zmod5_not_sq2 hsq
      · rw [h2] at hsq; exact zmod5_not_sq3 hsq
    · exact h
  have hleg2 : legendreSym 5 (2 : ℤ) = -1 := hnsq 2 (Or.inl rfl)
  have hleg7 : legendreSym 5 (7 : ℤ) = -1 := hnsq 7 (Or.inl rfl)
  have hleg17 : legendreSym 5 (17 : ℤ) = -1 := hnsq 17 (Or.inl rfl)
  have hleg97 : legendreSym 5 (97 : ℤ) = -1 := hnsq 97 (Or.inl rfl)
  have hleg173 : legendreSym 5 (173 : ℤ) = -1 := hnsq 173 (Or.inr rfl)
  have hleg79873 : legendreSym 5 (79873 : ℤ) = -1 := hnsq 79873 (Or.inr rfl)
  have hd_leg : legendreSym 5 (d0 : ℤ) =
      (if 2 ∣ d0 then -1 else 1) * (if 7 ∣ d0 then -1 else 1) *
      (if 17 ∣ d0 then -1 else 1) * (if 97 ∣ d0 then -1 else 1) *
      (if 173 ∣ d0 then -1 else 1) * (if 79873 ∣ d0 then -1 else 1) := by
    conv_lhs => rw [hd_eq]
    simp only [S, Finset.prod_insert (by decide : 2 ∉ ({7, 17, 97, 173, 79873} : Finset ℕ)),
      Finset.prod_insert (by decide : 7 ∉ ({17, 97, 173, 79873} : Finset ℕ)),
      Finset.prod_insert (by decide : 17 ∉ ({97, 173, 79873} : Finset ℕ)),
      Finset.prod_insert (by decide : 97 ∉ ({173, 79873} : Finset ℕ)),
      Finset.prod_insert (by decide : 173 ∉ ({79873} : Finset ℕ)),
      Finset.prod_singleton, Nat.cast_mul, legendreSym.mul]
    have hl : ∀ (b : Prop) [Decidable b] (p : ℕ),
        legendreSym 5 ((if b then p else 1 : ℕ) : ℤ) = if b then legendreSym 5 (p : ℤ) else 1 := by
      intro b _ p; split_ifs <;> simp
    rw [hl, hl, hl, hl, hl, hl]
    simp only [Nat.cast_ofNat, hleg2, hleg7, hleg17, hleg97, hleg173, hleg79873]
    ring
  have hd0_ne : ((d0 : ℤ) : ZMod 5) ≠ 0 := by
    intro h0
    have h5d : 5 ∣ d0 := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (d0 : ℤ) 5).mp (by simpa using h0))
    have : 5 ∣ 319003017494 := dvd_trans h5d hd0
    norm_num at this
  have hd_pow : legendreSym 5 (d0 : ℤ) = (-1 : ℤ) ^ ((if 2 ∣ d0 then 1 else 0) +
      (if 7 ∣ d0 then 1 else 0) + (if 17 ∣ d0 then 1 else 0) + (if 97 ∣ d0 then 1 else 0) +
      (if 173 ∣ d0 then 1 else 0) + (if 79873 ∣ d0 then 1 else 0)) := by
    rw [hd_leg, ite_neg_one_eq_pow, ite_neg_one_eq_pow, ite_neg_one_eq_pow, ite_neg_one_eq_pow,
      ite_neg_one_eq_pow, ite_neg_one_eq_pow, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  constructor
  · rintro ⟨k, hk⟩
    rw [← show legendreSym 5 (d0 : ℤ) = 1 ↔ IsSquare (d0 : ZMod 5) from by
      simpa using legendreSym.eq_one_iff 5 hd0_ne, hd_pow, hk, ← two_mul, pow_mul]
    norm_num
  · rintro ⟨k, hk⟩
    rw [← show legendreSym 5 (d0 : ℤ) = 1 ↔ IsSquare (d0 : ZMod 5) from by
      simpa using legendreSym.eq_one_iff 5 hd0_ne, hd_pow, hk, pow_add, pow_mul]
    norm_num

private lemma alphaDualHom_797507543735_hsupp :
    ∀ Q' : (EnDual (797507543735 : ℚ)).toAffine.Point, ∀ r : ℕ, r.Prime →
      r ∉ ({2, 5, 7, 17, 97, 173, 79873} : Finset ℕ) →
      Even (padicValRat r (alphaDual 797507543735 Q')) := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp97 : Nat.Prime 97 := by norm_num
  have hp173 : Nat.Prime 173 := by norm_num
  have hp79873 : Nat.Prime 79873 := by norm_num
  intro Q' r hr hrS
  have hmem := alphaDualHom_mem_Q_S_2 (n := 797507543735) (by norm_num) Q'
  have hr_sup : r ∉ supportPrimes 797507543735 := by
    intro hs; apply hrS
    rw [supportPrimes, Nat.mem_primeFactors] at hs
    have hdvd : r ∣ 2 * 5 * 7 * 17 * 97 * 173 * 79873 := by
      simpa [show Int.natAbs (2 * 797507543735) = 2 * 5 * 7 * 17 * 97 * 173 * 79873 by norm_num] using hs.2.1
    rcases hr.dvd_mul.mp hdvd with hpre | h79873
    · rcases hr.dvd_mul.mp hpre with hpre2 | h173
      · rcases hr.dvd_mul.mp hpre2 with hpre3 | h97
        · rcases hr.dvd_mul.mp hpre3 with hpre4 | h17
          · rcases hr.dvd_mul.mp hpre4 with hpre5 | h7
            · rcases hr.dvd_mul.mp hpre5 with h2 | h5
              · rw [(Nat.prime_dvd_prime_iff_eq hr hp2).mp h2]; simp
              · rw [(Nat.prime_dvd_prime_iff_eq hr hp5).mp h5]; simp
            · rw [(Nat.prime_dvd_prime_iff_eq hr hp7).mp h7]; simp
          · rw [(Nat.prime_dvd_prime_iff_eq hr hp17).mp h17]; simp
        · rw [(Nat.prime_dvd_prime_iff_eq hr hp97).mp h97]; simp
      · rw [(Nat.prime_dvd_prime_iff_eq hr hp173).mp h173]; simp
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp79873).mp h79873]; simp
  have hpar := hmem r hr hr_sup
  change padicParity r (QuotientGroup.mk _) = 1 at hpar
  rwa [padicParity_mk_eq_one_iff hr, Units.val_mk0] at hpar

private lemma alphaDualHom_797507543735_hno7
    {d cN : ℕ} (hd_dvd : d ∣ 2 * 797507543735)
    (hdc : (d : ℤ) * (cN : ℤ) = 4 * (797507543735 : ℤ) ^ 2)
    (hno_sq : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ 2 * 797507543735)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = (d : ℤ) * U ^ 4 + (cN : ℤ) * V ^ 4) :
    ¬ 7 ∣ d := by
  have hp7 : Nat.Prime 7 := by norm_num
  intro h7d
  have h7dZ : (7 : ℤ) ∣ (d : ℤ) := by exact_mod_cast h7d
  have h7Z : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp hp7
  obtain ⟨d₀, hd₀⟩ := h7d
  have h7_ndvd_d0 : ¬ 7 ∣ d₀ := fun h =>
    hno_sq 7 hp7 (dvd_trans (by rw [hd₀, pow_two]; exact mul_dvd_mul_left 7 h) hd_dvd)
  have h7cZ : (7 : ℤ) ∣ (cN : ℤ) := by
    have hdiv : (7 : ℤ) ∣ (d₀ : ℤ) * (cN : ℤ) := by
      have hdiv_d : (d : ℤ) * (cN : ℤ) = 7 * (7 * (4 * 113929649105 ^ 2)) := by
        rw [hdc]; norm_num
      have hmul : (7 : ℤ) * ((d₀ : ℤ) * (cN : ℤ)) = 7 * (7 * (4 * 113929649105 ^ 2)) := by
        calc (7 : ℤ) * ((d₀ : ℤ) * (cN : ℤ)) = (d : ℤ) * (cN : ℤ) := by
              rw [hd₀, Nat.cast_mul]; ring
          _ = 7 * (7 * (4 * 113929649105 ^ 2)) := hdiv_d
      exact ⟨4 * 113929649105 ^ 2, mul_left_cancel₀ (by norm_num) hmul⟩
    exact (h7Z.dvd_or_dvd hdiv).resolve_left (fun hdZ => h7_ndvd_d0 (Int.natCast_dvd.mp hdZ))
  exact no_primitive_sol_dual_of_prime_mod_four_eq_three hp7 (by norm_num)
    (by norm_num) (by norm_num) h7dZ h7cZ hdc hcop heq

private lemma alphaDualHom_797507543735_hev_7
    {d cN : ℕ} (hd_no7 : d ∣ 227859298210) (hno7 : ¬ 7 ∣ d)
    (hdc : (d : ℤ) * (cN : ℤ) = 4 * (797507543735 : ℤ) ^ 2)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = (d : ℤ) * U ^ 4 + (cN : ℤ) * V ^ 4) :
    Even ((if 5 ∣ d then 1 else 0) + (if 17 ∣ d then 1 else 0) +
      (if 97 ∣ d then 1 else 0) + (if 173 ∣ d then 1 else 0) + (if 79873 ∣ d then 1 else 0)) := by
  have hp7 : Nat.Prime 7 := by norm_num
  have : Fact (Nat.Prime 7) := ⟨hp7⟩
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have hd_nsq : ¬ IsSquare (d : ZMod 7) := (zmod7_legendre_of_dvd_227859298210 hd_no7).2 hodd
  have h49_c : (49 : ℤ) ∣ (cN : ℤ) := by
    have hd_cop : IsCoprime (49 : ℤ) (d : ℤ) :=
      (Int.isCoprime_iff_nat_coprime).mpr (by
        simpa using (hp7.coprime_iff_not_dvd.mpr hno7).pow_left (n := 2))
    exact hd_cop.dvd_of_dvd_mul_left ⟨4 * 113929649105 ^ 2, by rw [hdc]; norm_num⟩
  obtain ⟨c0, hc0⟩ := h49_c
  have hdc0 : (d : ℤ) * c0 = 4 * 113929649105 ^ 2 := by
    apply mul_left_cancel₀ (by norm_num : (49 : ℤ) ≠ 0)
    calc (49 : ℤ) * ((d : ℤ) * c0) = (d : ℤ) * (49 * c0) := by ring
      _ = (d : ℤ) * (cN : ℤ) := by rw [← hc0]
      _ = 4 * 797507543735 ^ 2 := hdc
      _ = 49 * (4 * 113929649105 ^ 2) := by norm_num
  have heq' := heq; rw [hc0] at heq'
  have hz1 := congrArg (Int.cast : ℤ → ZMod 7) heq'
  push_cast at hz1
  rw [show (49 : ZMod 7) = 0 from rfl] at hz1
  simp only [zero_mul, mul_zero, add_zero] at hz1
  have hsol1 := zmod_sq_eq_zero_of_non_square hd_nsq (W : ZMod 7) ((U : ZMod 7) ^ 2)
    (by linear_combination hz1)
  have hU0 : (U : ZMod 7) = 0 :=
    mul_self_eq_zero.mp (by linear_combination hsol1.2 : (U : ZMod 7) * (U : ZMod 7) = 0)
  have h7U : (7 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 7).mp hU0
  have h7W : (7 : ℤ) ∣ W := (ZMod.intCast_zmod_eq_zero_iff_dvd W 7).mp hsol1.1
  obtain ⟨U₁, rfl⟩ := id h7U
  obtain ⟨W₁, rfl⟩ := id h7W
  have heq2 : W₁ ^ 2 = 49 * (d : ℤ) * U₁ ^ 4 + c0 * V ^ 4 := by
    apply mul_left_cancel₀ (by norm_num : (49 : ℤ) ≠ 0)
    rw [hc0] at heq; linear_combination heq
  have hz2 := congrArg (Int.cast : ℤ → ZMod 7) heq2
  push_cast at hz2
  rw [show (49 : ZMod 7) = 0 from rfl, zero_mul, zero_mul, zero_add] at hz2
  have hc0_nsq : ¬ IsSquare (c0 : ZMod 7) := by
    intro ⟨z, hz⟩
    apply hd_nsq
    have hc0_mod : (d : ZMod 7) * (c0 : ZMod 7) = (2 * (113929649105 : ZMod 7)) ^ 2 := by
      have := congrArg (Int.cast : ℤ → ZMod 7) hdc0
      push_cast at this; linear_combination this
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hz
      rw [hz, mul_zero] at hc0_mod
      have h7 : (7 : ℤ) ∣ (2 * 113929649105 : ℤ) ^ 2 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 * 113929649105 : ℤ) ^ 2) 7).mp (by exact_mod_cast hc0_mod.symm)
      norm_num at h7
    refine ⟨(2 * (113929649105 : ZMod 7)) * z⁻¹, ?_⟩
    calc (d : ZMod 7) = ((d : ZMod 7) * (c0 : ZMod 7)) * (z * z)⁻¹ := by
          rw [mul_assoc, hz, mul_inv_cancel₀ (mul_ne_zero hz0 hz0), mul_one]
      _ = (2 * (113929649105 : ZMod 7)) ^ 2 * (z * z)⁻¹ := by rw [hc0_mod]
      _ = ((2 * (113929649105 : ZMod 7)) * z⁻¹) * ((2 * (113929649105 : ZMod 7)) * z⁻¹) := by
          rw [mul_inv_rev]; ring
  have hsol2 := zmod_sq_eq_zero_of_non_square hc0_nsq (W₁ : ZMod 7) ((V : ZMod 7) ^ 2)
    (by linear_combination hz2)
  have hV0 : (V : ZMod 7) = 0 :=
    mul_self_eq_zero.mp (by linear_combination hsol2.2 : (V : ZMod 7) * (V : ZMod 7) = 0)
  have h7V : (7 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 7).mp hV0
  have hunit : IsUnit (7 : ℤ) := hcop.isUnit_of_dvd' ⟨U₁, by ring⟩ h7V
  rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h

private lemma alphaDualHom_797507543735_hmod5_dvd5
    {d0 cN : ℕ} (hd_dvd : 5 * d0 ∣ 2 * 797507543735)
    (hdc : ((5 * d0 : ℕ) : ℤ) * (cN : ℤ) = 4 * (797507543735 : ℤ) ^ 2)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = ((5 * d0 : ℕ) : ℤ) * U ^ 4 + (cN : ℤ) * V ^ 4)
    (hev5 : Even ((if 2 ∣ d0 then 1 else 0) + (if 7 ∣ d0 then 1 else 0) +
      (if 17 ∣ d0 then 1 else 0) + (if 97 ∣ d0 then 1 else 0) +
      (if 173 ∣ d0 then 1 else 0) + (if 79873 ∣ d0 then 1 else 0))) :
    False := by
  have hp5 : Nat.Prime 5 := by norm_num
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  have hd0_dvd : d0 ∣ 319003017494 := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 5)).mp
    (by simpa [show 5 * 319003017494 = 2 * 797507543735 by norm_num] using hd_dvd)
  have h5_ndvd_d0 : ¬ 5 ∣ d0 := fun h => by
    have : 5 ∣ 319003017494 := dvd_trans h hd0_dvd
    norm_num at this
  have hd0_sq : IsSquare (d0 : ZMod 5) := (zmod5_legendre_of_dvd_319003017494 hd0_dvd).1 hev5
  have hc_eq : (5 : ℤ) ∣ cN := by
    have hmul : (5 : ℤ) * ((d0 : ℤ) * (cN : ℤ)) = 5 * (5 * (4 * 159501508747 ^ 2)) := by
      calc (5 : ℤ) * ((d0 : ℤ) * (cN : ℤ)) = ((5 * d0 : ℕ) : ℤ) * (cN : ℤ) := by push_cast; ring
        _ = 4 * 797507543735 ^ 2 := hdc
        _ = 5 * (5 * (4 * 159501508747 ^ 2)) := by norm_num
    have hdc0 : (d0 : ℤ) * (cN : ℤ) = 5 * (4 * 159501508747 ^ 2) :=
      mul_left_cancel₀ (by norm_num) hmul
    have hd0_cop : IsCoprime (5 : ℤ) (d0 : ℤ) :=
      (Int.isCoprime_iff_nat_coprime).mpr (by simpa using hp5.coprime_iff_not_dvd.mpr h5_ndvd_d0)
    exact hd0_cop.dvd_of_dvd_mul_left ⟨4 * 159501508747 ^ 2, hdc0⟩
  obtain ⟨c0, hc0⟩ := hc_eq
  have hdc0 : (d0 : ℤ) * c0 = 4 * 159501508747 ^ 2 := by
    apply mul_left_cancel₀ (by norm_num : (25 : ℤ) ≠ 0)
    calc (25 : ℤ) * ((d0 : ℤ) * c0) = ((5 * d0 : ℕ) : ℤ) * (5 * c0) := by push_cast; ring
      _ = ((5 * d0 : ℕ) : ℤ) * (cN : ℤ) := by rw [← hc0]
      _ = 4 * 797507543735 ^ 2 := hdc
      _ = 25 * (4 * 159501508747 ^ 2) := by norm_num
  have h5W : (5 : ℤ) ∣ W ^ 2 := by
    refine ⟨(d0 : ℤ) * U ^ 4 + c0 * V ^ 4, ?_⟩
    have heq' := heq; rw [hc0] at heq'; push_cast at heq'; linear_combination heq'
  obtain ⟨W₁, rfl⟩ := (Nat.prime_iff_prime_int.mp hp5).dvd_of_dvd_pow h5W
  have heq1 : 5 * W₁ ^ 2 = (d0 : ℤ) * U ^ 4 + c0 * V ^ 4 := by
    apply mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0)
    have heq' := heq; rw [hc0] at heq'; push_cast at heq'; linear_combination heq'
  have hz := congrArg (Int.cast : ℤ → ZMod 5) heq1
  push_cast at hz
  rw [show (5 : ZMod 5) = 0 from rfl, zero_mul] at hz
  have hc_mod : (d0 : ZMod 5) * (c0 : ZMod 5) = (2 * (159501508747 : ZMod 5)) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ZMod 5) hdc0
    push_cast at this; linear_combination this
  have hmul : (d0 : ZMod 5) ^ 2 * (U : ZMod 5) ^ 4 +
      (2 * (159501508747 : ZMod 5)) ^ 2 * (V : ZMod 5) ^ 4 = 0 := by
    calc (d0 : ZMod 5) ^ 2 * (U : ZMod 5) ^ 4 + (2 * (159501508747 : ZMod 5)) ^ 2 * (V : ZMod 5) ^ 4
        = (d0 : ZMod 5) * ((d0 : ZMod 5) * (U : ZMod 5) ^ 4 + (c0 : ZMod 5) * (V : ZMod 5) ^ 4) := by
          rw [← hc_mod]; ring
      _ = (d0 : ZMod 5) * 0 := by rw [← hz]
      _ = 0 := mul_zero _
  have hd0_ne : (d0 : ZMod 5) ≠ 0 := by
    intro h0
    exact h5_ndvd_d0 (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (d0 : ℤ) 5).mp (by simpa using h0)))
  obtain ⟨r, hr⟩ := hd0_sq
  have hr0 : r ≠ 0 := by intro h; apply hd0_ne; rw [hr, h, mul_zero]
  have hUV := zmod5_check_add_159501508747 r (U : ZMod 5) (V : ZMod 5) hr0 (by rw [← hr]; exact hmul)
  have h5U : (5 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 5).mp hUV.1
  have h5V : (5 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 5).mp hUV.2
  have hunit : IsUnit (5 : ℤ) := hcop.isUnit_of_dvd' h5U h5V
  rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h

private lemma alphaDualHom_797507543735_hmod5_ndvd5
    {d cN : ℕ} (hd_no7 : d ∣ 227859298210) (h5d : ¬ 5 ∣ d)
    (hdc : (d : ℤ) * (cN : ℤ) = 4 * (797507543735 : ℤ) ^ 2)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = (d : ℤ) * U ^ 4 + (cN : ℤ) * V ^ 4)
    (hodd5 : Odd ((if 2 ∣ d then 1 else 0) + (if 7 ∣ d then 1 else 0) +
      (if 17 ∣ d then 1 else 0) + (if 97 ∣ d then 1 else 0) +
      (if 173 ∣ d then 1 else 0) + (if 79873 ∣ d then 1 else 0))) :
    False := by
  have hp5 : Nat.Prime 5 := by norm_num
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  have hd_dvd0 : d ∣ 319003017494 :=
    (hp5.coprime_iff_not_dvd.mpr h5d).symm.dvd_of_dvd_mul_left
      (by simpa [show 5 * 319003017494 = 7 * 227859298210 by norm_num] using
        Nat.dvd_mul_left_of_dvd hd_no7 7)
  have hd_nsq : ¬ IsSquare (d : ZMod 5) := (zmod5_legendre_of_dvd_319003017494 hd_dvd0).2 hodd5
  have h25_c : (25 : ℤ) ∣ cN := by
    have hd_cop : IsCoprime (25 : ℤ) (d : ℤ) :=
      (Int.isCoprime_iff_nat_coprime).mpr (by
        simpa using (hp5.coprime_iff_not_dvd.mpr h5d).pow_left (n := 2))
    exact hd_cop.dvd_of_dvd_mul_left ⟨4 * 159501508747 ^ 2, by rw [hdc]; norm_num⟩
  obtain ⟨c0, hc0⟩ := h25_c
  have hdc0 : (d : ℤ) * c0 = 4 * 159501508747 ^ 2 := by
    apply mul_left_cancel₀ (by norm_num : (25 : ℤ) ≠ 0)
    calc (25 : ℤ) * ((d : ℤ) * c0) = (d : ℤ) * (25 * c0) := by ring
      _ = (d : ℤ) * (cN : ℤ) := by rw [← hc0]
      _ = 4 * 797507543735 ^ 2 := hdc
      _ = 25 * (4 * 159501508747 ^ 2) := by norm_num
  have heq' := heq; rw [hc0] at heq'
  have hz1 := congrArg (Int.cast : ℤ → ZMod 5) heq'
  push_cast at hz1
  rw [show (25 : ZMod 5) = 0 from rfl] at hz1
  simp only [zero_mul, mul_zero, add_zero] at hz1
  have hsol1 := zmod_sq_eq_zero_of_non_square hd_nsq (W : ZMod 5) ((U : ZMod 5) ^ 2)
    (by linear_combination hz1)
  have hU0 : (U : ZMod 5) = 0 :=
    mul_self_eq_zero.mp (by linear_combination hsol1.2 : (U : ZMod 5) * (U : ZMod 5) = 0)
  have h5U : (5 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 5).mp hU0
  have h5W : (5 : ℤ) ∣ W := (ZMod.intCast_zmod_eq_zero_iff_dvd W 5).mp hsol1.1
  obtain ⟨U₁, rfl⟩ := id h5U
  obtain ⟨W₁, rfl⟩ := id h5W
  have heq2 : W₁ ^ 2 = 25 * (d : ℤ) * U₁ ^ 4 + c0 * V ^ 4 := by
    apply mul_left_cancel₀ (by norm_num : (25 : ℤ) ≠ 0)
    rw [hc0] at heq; linear_combination heq
  have hz2 := congrArg (Int.cast : ℤ → ZMod 5) heq2
  push_cast at hz2
  rw [show (25 : ZMod 5) = 0 from rfl, zero_mul, zero_mul, zero_add] at hz2
  have hc0_nsq : ¬ IsSquare (c0 : ZMod 5) := by
    intro ⟨z, hz⟩
    apply hd_nsq
    have hc0_mod : (d : ZMod 5) * (c0 : ZMod 5) = (2 * (159501508747 : ZMod 5)) ^ 2 := by
      have := congrArg (Int.cast : ℤ → ZMod 5) hdc0
      push_cast at this; linear_combination this
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hz
      rw [hz, mul_zero] at hc0_mod
      have h5 : (5 : ℤ) ∣ (2 * 159501508747 : ℤ) ^ 2 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 * 159501508747 : ℤ) ^ 2) 5).mp (by exact_mod_cast hc0_mod.symm)
      norm_num at h5
    refine ⟨(2 * (159501508747 : ZMod 5)) * z⁻¹, ?_⟩
    calc (d : ZMod 5) = ((d : ZMod 5) * (c0 : ZMod 5)) * (z * z)⁻¹ := by
          rw [mul_assoc, hz, mul_inv_cancel₀ (mul_ne_zero hz0 hz0), mul_one]
      _ = (2 * (159501508747 : ZMod 5)) ^ 2 * (z * z)⁻¹ := by rw [hc0_mod]
      _ = ((2 * (159501508747 : ZMod 5)) * z⁻¹) * ((2 * (159501508747 : ZMod 5)) * z⁻¹) := by
          rw [mul_inv_rev]; ring
  have hsol2 := zmod_sq_eq_zero_of_non_square hc0_nsq (W₁ : ZMod 5) ((V : ZMod 5) ^ 2)
    (by linear_combination hz2)
  have hV0 : (V : ZMod 5) = 0 :=
    mul_self_eq_zero.mp (by linear_combination hsol2.2 : (V : ZMod 5) * (V : ZMod 5) = 0)
  have h5V : (5 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 5).mp hV0
  have hunit : IsUnit (5 : ℤ) := hcop.isUnit_of_dvd' ⟨U₁, by ring⟩ h5V
  rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h

private lemma alphaDualHom_797507543735_hmod5_rule
    {d cN : ℕ} (hd_dvd : d ∣ 2 * 797507543735) (hd_no7 : d ∣ 227859298210)
    (hdc : (d : ℤ) * (cN : ℤ) = 4 * (797507543735 : ℤ) ^ 2)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = (d : ℤ) * U ^ 4 + (cN : ℤ) * V ^ 4) :
    ¬ (5 ∣ d ↔ Even ((if 2 ∣ d then 1 else 0) + (if 7 ∣ d then 1 else 0) +
      (if 17 ∣ d then 1 else 0) + (if 97 ∣ d then 1 else 0) +
      (if 173 ∣ d then 1 else 0) + (if 79873 ∣ d then 1 else 0))) := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp97 : Nat.Prime 97 := by norm_num
  have hp173 : Nat.Prime 173 := by norm_num
  have hp79873 : Nat.Prime 79873 := by norm_num
  intro hbad
  by_cases h5d : 5 ∣ d
  · have hev5 := hbad.mp h5d
    obtain ⟨d0, hd_eq5⟩ := h5d
    have h2_iff : 2 ∣ 5 * d0 ↔ 2 ∣ d0 := (hp2.coprime_iff_not_dvd.mpr (by norm_num)).dvd_mul_left
    have h7_iff : 7 ∣ 5 * d0 ↔ 7 ∣ d0 := (hp7.coprime_iff_not_dvd.mpr (by norm_num)).dvd_mul_left
    have h17_iff : 17 ∣ 5 * d0 ↔ 17 ∣ d0 := (hp17.coprime_iff_not_dvd.mpr (by norm_num)).dvd_mul_left
    have h97_iff : 97 ∣ 5 * d0 ↔ 97 ∣ d0 := (hp97.coprime_iff_not_dvd.mpr (by norm_num)).dvd_mul_left
    have h173_iff : 173 ∣ 5 * d0 ↔ 173 ∣ d0 := (hp173.coprime_iff_not_dvd.mpr (by norm_num)).dvd_mul_left
    have h79873_iff : 79873 ∣ 5 * d0 ↔ 79873 ∣ d0 := (hp79873.coprime_iff_not_dvd.mpr (by norm_num)).dvd_mul_left
    simp only [hd_eq5, h2_iff, h7_iff, h17_iff, h97_iff, h173_iff, h79873_iff] at hev5
    subst hd_eq5
    exact alphaDualHom_797507543735_hmod5_dvd5 hd_dvd hdc hcop heq hev5
  · have hodd5 : Odd ((if 2 ∣ d then 1 else 0) + (if 7 ∣ d then 1 else 0) +
        (if 17 ∣ d then 1 else 0) + (if 97 ∣ d then 1 else 0) +
        (if 173 ∣ d then 1 else 0) + (if 79873 ∣ d then 1 else 0)) := by
      by_contra hev
      exact h5d (hbad.mpr (Nat.not_odd_iff_even.mp hev))
    exact alphaDualHom_797507543735_hmod5_ndvd5 hd_no7 h5d hdc hcop heq hodd5

private lemma alphaDualHom_797507543735_rules (hnQ : (797507543735 : ℚ) ≠ 0) :
    ∀ Q : (EnDual (797507543735 : ℚ)).toAffine.Point,
      padicParity 2 (alphaDualHom hnQ Q).toMul = 1 ∧
      padicParity 7 (alphaDualHom hnQ Q).toMul = 1 ∧
      padicParity 5 (alphaDualHom hnQ Q).toMul =
        padicParity 17 (alphaDualHom hnQ Q).toMul *
        padicParity 97 (alphaDualHom hnQ Q).toMul *
        padicParity 173 (alphaDualHom hnQ Q).toMul *
        padicParity 79873 (alphaDualHom hnQ Q).toMul := by
  have hnZ : (797507543735 : ℤ) ≠ 0 := by norm_num
  let S : Finset ℕ := {2, 5, 7, 17, 97, 173, 79873}
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp97 : Nat.Prime 97 := by norm_num
  have hp173 : Nat.Prime 173 := by norm_num
  have hp79873 : Nat.Prime 79873 := by norm_num
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

  have hprod : ∏ p ∈ S, p = 2 * 797507543735 := by
    simp only [S, Finset.prod_insert not_mem_2, Finset.prod_insert not_mem_5, Finset.prod_insert not_mem_7, Finset.prod_insert not_mem_17, Finset.prod_insert not_mem_97, Finset.prod_insert not_mem_173, Finset.prod_singleton]
    norm_num
  have hno_sq : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ 2 * 797507543735 := by
    intro q hq hq2
    have hqd : q ∣ 2 * 5 * 7 * 17 * 97 * 173 * 79873 := by
      rw [show 2 * 5 * 7 * 17 * 97 * 173 * 79873 = 2 * 797507543735 by norm_num]
      exact dvd_trans (dvd_pow_self q two_ne_zero) hq2
    rcases hq.dvd_mul.mp hqd with hpre | h79873
    · rcases hq.dvd_mul.mp hpre with hpre2 | h173
      · rcases hq.dvd_mul.mp hpre2 with hpre3 | h97
        · rcases hq.dvd_mul.mp hpre3 with hpre4 | h17
          · rcases hq.dvd_mul.mp hpre4 with hpre5 | h7
            · rcases hq.dvd_mul.mp hpre5 with h2 | h5
              · rw [(Nat.prime_dvd_prime_iff_eq hq hp2).mp h2] at hq2; norm_num at hq2
              · rw [(Nat.prime_dvd_prime_iff_eq hq hp5).mp h5] at hq2; norm_num at hq2
            · rw [(Nat.prime_dvd_prime_iff_eq hq hp7).mp h7] at hq2; norm_num at hq2
          · rw [(Nat.prime_dvd_prime_iff_eq hq hp17).mp h17] at hq2; norm_num at hq2
        · rw [(Nat.prime_dvd_prime_iff_eq hq hp97).mp h97] at hq2; norm_num at hq2
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp173).mp h173] at hq2; norm_num at hq2
    · rw [(Nat.prime_dvd_prime_iff_eq hq hp79873).mp h79873] at hq2; norm_num at hq2
  have hsupp : ∀ Q' : (EnDual (797507543735 : ℚ)).toAffine.Point, ∀ r : ℕ, r.Prime → r ∉ S →
      Even (padicValRat r (alphaDual 797507543735 Q')) := alphaDualHom_797507543735_hsupp
  intro Q
  · obtain ⟨r, hr0, ha_eq0⟩ := dual_sqClass_oddSupport_equation (n := 797507543735) (by norm_num) S hS hsupp Q
    obtain ⟨d, hd_eq_prod⟩ : ∃ d, d = oddSupportProd S (alphaDual (797507543735 : ℚ) Q) := ⟨_, rfl⟩
    have ha_eq : alphaDual (797507543735 : ℚ) Q = (d : ℚ) * r ^ 2 := by rw [hd_eq_prod]; exact ha_eq0
    have hd_pos : 0 < d := by rw [hd_eq_prod]; exact oddSupportProd_pos hS _
    have hd_dvd : d ∣ 2 * 797507543735 := by
      rw [hd_eq_prod]
      have h1 := oddSupportProd_dvd_prod S (alphaDual (797507543735 : ℚ) Q)
      rwa [hprod] at h1
    have hpar_eq : ∀ q : ℕ, q.Prime → ¬ q ∣ d →
        padicParity q (alphaDualHom hnQ Q).toMul = 1 := by
      intro q hq hq_ndvd
      change padicParity q (QuotientGroup.mk _) = 1
      rw [padicParity_mk_eq_one_iff hq, Units.val_mk0]
      have : Fact q.Prime := ⟨hq⟩
      have h_eq' : alphaDual 797507543735 Q = (d : ℚ) * r ^ 2 := ha_eq
      rw [h_eq', padicValRat.mul (by exact_mod_cast hd_pos.ne') (pow_ne_zero 2 hr0), padicValRat.pow]
      have hvd : padicValRat q (d : ℚ) = 0 := by
        simpa using padicValRat_int_zero_of_not_dvd' hq
          (fun (hdZ : (q : ℤ) ∣ (d : ℤ)) => hq_ndvd (Int.natCast_dvd.mp hdZ))
      rw [hvd, zero_add]; push_cast; exact ⟨padicValRat q r, two_mul _⟩
    have hpar_dvd : ∀ q : ℕ, q.Prime → q ∣ d →
        padicParity q (alphaDualHom hnQ Q).toMul ≠ 1 := by
      intro q hq hqd hpar
      change padicParity q (QuotientGroup.mk _) = 1 at hpar
      rw [padicParity_mk_eq_one_iff hq, Units.val_mk0] at hpar
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨m, hm_eq⟩ := id hqd
      have hqm : ¬ (q : ℤ) ∣ (m : ℤ) := fun hmZ =>
        hno_sq q hq (dvd_trans (by rw [hm_eq, pow_two]; exact mul_dvd_mul_left q (Int.natCast_dvd.mp hmZ)) hd_dvd)
      have hm_pos : 0 < m := by
        by_contra hm0; have hm0' : m = 0 := by omega
        rw [hm0', mul_zero] at hm_eq; omega
      have hmQ0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      have h_eq' : alphaDual 797507543735 Q = (q : ℚ) * ((m : ℚ) * r ^ 2) := by
        calc alphaDual 797507543735 Q = (d : ℚ) * r ^ 2 := ha_eq
          _ = (q : ℚ) * ((m : ℚ) * r ^ 2) := by rw [hm_eq, Nat.cast_mul]; ring
      rw [h_eq', padicValRat.mul (by exact_mod_cast hq.ne_zero) (mul_ne_zero hmQ0 (pow_ne_zero 2 hr0)),
          padicValRat.mul hmQ0 (pow_ne_zero 2 hr0), padicValRat_prime_self' hq,
          show padicValRat q (m : ℚ) = 0 from by
            simpa using padicValRat_int_zero_of_not_dvd' hq hqm,
          padicValRat.pow] at hpar
      push_cast at hpar
      obtain ⟨k, hk⟩ := hpar
      omega
    rcases Q with _ | ⟨X, Y, hns⟩
    · have hpar0 : ∀ q : ℕ, padicParity q (alphaDualHom hnQ .zero).toMul = 1 := fun q => by
        rw [show (Affine.Point.zero : (EnDual (797507543735 : ℚ)).toAffine.Point) = 0 from rfl,
          map_zero, show (Additive.toMul (0 : Additive SqClass)) = 1 from rfl, map_one]
      refine ⟨hpar0 2, hpar0 7, ?_⟩
      rw [hpar0 5, hpar0 17, hpar0 97, hpar0 173, one_mul, one_mul, hpar0 79873, mul_one]
    · by_cases hX : X = 0
      · subst hX
        have haX : Units.mk0 (alphaDual 797507543735 (.some 0 Y hns)) (alphaDual_ne_zero _ _) =
            Units.mk0 (1 : ℚ) (by norm_num) := by ext; exact alphaDual_some_zero (797507543735 : ℚ) Y hns
        have ha0 : (alphaDualHom hnQ (.some 0 Y hns)).toMul = 1 := by
          rw [show (alphaDualHom hnQ (.some 0 Y hns)).toMul =
            QuotientGroup.mk (Units.mk0 (alphaDual 797507543735 (.some 0 Y hns)) (alphaDual_ne_zero _ _)) from rfl,
            haX, show (Units.mk0 (1 : ℚ) (by norm_num) : ℚˣ) = 1 from Units.ext rfl, QuotientGroup.mk_one]
        have hpar1 : ∀ q : ℕ, padicParity q (alphaDualHom hnQ (.some 0 Y hns)).toMul = 1 :=
          fun q => by rw [ha0, map_one]
        refine ⟨hpar1 2, hpar1 7, ?_⟩
        rw [hpar1 5, hpar1 17, hpar1 97, hpar1 173, one_mul, one_mul, hpar1 79873, mul_one]
      · have ha_eq' : X = (d : ℚ) * r ^ 2 := by
          simpa only [alphaDual_some_ne_zero hX] using ha_eq
        have hcurve := (EnDual_equation_iff 797507543735 X Y).mp hns.1
        obtain ⟨cN, hcN⟩ := dvd_trans hd_dvd (show 2 * 797507543735 ∣ 4 * 797507543735 ^ 2 by norm_num)
        have hdc : (d : ℤ) * (cN : ℤ) = 4 * (797507543735 : ℤ) ^ 2 := by exact_mod_cast hcN.symm
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := 797507543735) (d := d) (c := cN)
            (by exact_mod_cast hd_pos.ne') hdc
            (by rw [hd_eq_prod]; exact oddSupportProd_int_dvd_of_dvd_sq S hS _)
            hX hcurve hr0 ha_eq'
        clear hd_eq_prod ha_eq0
        have hno7 : ¬ 7 ∣ d :=
          alphaDualHom_797507543735_hno7 hd_dvd hdc hno_sq hcop heq
        have hd_no7 : d ∣ 227859298210 :=
          (hp7.coprime_iff_not_dvd.mpr hno7).symm.dvd_of_dvd_mul_left
            (by simpa [show 7 * 227859298210 = 2 * 797507543735 by norm_num] using hd_dvd)
        have hev_7 := alphaDualHom_797507543735_hev_7 hd_no7 hno7 hdc hcop heq
        have hmod5_rule := alphaDualHom_797507543735_hmod5_rule hd_dvd hd_no7 hdc hcop heq
        have hno2 : ¬ 2 ∣ d := by
          intro h2d
          apply hmod5_rule
          rcases hev_7 with ⟨k, hk⟩
          simp only [h2d, hno7, ↓reduceIte]
          by_cases h5d : 5 ∣ d
          · simp only [h5d, ↓reduceIte] at hk
            exact ⟨fun _ => ⟨k, by omega⟩, fun _ => h5d⟩
          · simp only [h5d, ↓reduceIte] at hk
            exact ⟨fun h => False.elim (h5d h), fun ⟨m, hm⟩ => False.elim (by omega)⟩
        refine ⟨hpar_eq 2 hp2 hno2, hpar_eq 7 hp7 hno7, ?_⟩
        have p5 : padicParity 5 (alphaDualHom hnQ (.some X Y hns)).toMul = 1 ↔ ¬ 5 ∣ d :=
          ⟨fun h => fun hd => hpar_dvd 5 hp5 hd h, hpar_eq 5 hp5⟩
        have p17 : padicParity 17 (alphaDualHom hnQ (.some X Y hns)).toMul = 1 ↔ ¬ 17 ∣ d :=
          ⟨fun h => fun hd => hpar_dvd 17 hp17 hd h, hpar_eq 17 hp17⟩
        have p97 : padicParity 97 (alphaDualHom hnQ (.some X Y hns)).toMul = 1 ↔ ¬ 97 ∣ d :=
          ⟨fun h => fun hd => hpar_dvd 97 hp97 hd h, hpar_eq 97 hp97⟩
        have p173 : padicParity 173 (alphaDualHom hnQ (.some X Y hns)).toMul = 1 ↔ ¬ 173 ∣ d :=
          ⟨fun h => fun hd => hpar_dvd 173 hp173 hd h, hpar_eq 173 hp173⟩
        have p79873 : padicParity 79873 (alphaDualHom hnQ (.some X Y hns)).toMul = 1 ↔ ¬ 79873 ∣ d :=
          ⟨fun h => fun hd => hpar_dvd 79873 hp79873 hd h, hpar_eq 79873 hp79873⟩
        exact mul_zmod2_eq_prod4 p5 p17 p97 p173 p79873 hev_7

private lemma card_range_alphaDualHom_797507543735_le_16 :
    Nat.card (Set.range (alphaDualHom (by norm_num : (797507543735 : ℚ) ≠ 0))) ≤ 16 := by
  have hnQ : (797507543735 : ℚ) ≠ 0 := by norm_num
  let S : Finset ℕ := {2, 5, 7, 17, 97, 173, 79873}
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp97 : Nat.Prime 97 := by norm_num
  have hp173 : Nat.Prime 173 := by norm_num
  have hp79873 : Nat.Prime 79873 := by norm_num
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

  have hprod : ∏ p ∈ S, p = 2 * 797507543735 := by
    simp only [S, Finset.prod_insert not_mem_2, Finset.prod_insert not_mem_5, Finset.prod_insert not_mem_7, Finset.prod_insert not_mem_17, Finset.prod_insert not_mem_97, Finset.prod_insert not_mem_173, Finset.prod_singleton]
    norm_num
  have hsupp : ∀ Q' : (EnDual (797507543735 : ℚ)).toAffine.Point, ∀ r : ℕ, r.Prime → r ∉ S →
      Even (padicValRat r (alphaDual 797507543735 Q')) := alphaDualHom_797507543735_hsupp
  have hQ_rules := alphaDualHom_797507543735_rules hnQ
  let u : Set.range (alphaDualHom hnQ) → ℚˣ :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose
  have hu : ∀ y, QuotientGroup.mk (u y) = y.1.toMul :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose_spec
  let f : Set.range (alphaDualHom hnQ) → Bool × Bool × Bool × Bool :=
    fun y => (decide (padicParity 17 (QuotientGroup.mk (u y)) = 1),
              decide (padicParity 97 (QuotientGroup.mk (u y)) = 1),
              decide (padicParity 173 (QuotientGroup.mk (u y)) = 1),
              decide (padicParity 79873 (QuotientGroup.mk (u y)) = 1))
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    have hpar17 := mul_zmod2_eq_of_decide_eq' _ _ (congrArg Prod.fst h)
    have hpar97 := mul_zmod2_eq_of_decide_eq' _ _ (congrArg (fun x => x.2.1) h)
    have hpar173 := mul_zmod2_eq_of_decide_eq' _ _ (congrArg (fun x => x.2.2.1) h)
    have hpar79873 := mul_zmod2_eq_of_decide_eq' _ _ (congrArg (fun x => x.2.2.2) h)
    have hr_y : ∀ y : Set.range (alphaDualHom hnQ),
        padicParity 2 (QuotientGroup.mk (u y)) = 1 ∧
        padicParity 7 (QuotientGroup.mk (u y)) = 1 ∧
        padicParity 5 (QuotientGroup.mk (u y)) =
          padicParity 17 (QuotientGroup.mk (u y)) * padicParity 97 (QuotientGroup.mk (u y)) *
          padicParity 173 (QuotientGroup.mk (u y)) * padicParity 79873 (QuotientGroup.mk (u y)) := by
      intro y; obtain ⟨Q, hQ⟩ := y.2; have hr := hQ_rules Q; rw [hu y, ← hQ]; exact hr
    have hpar2 : padicParity 2 (QuotientGroup.mk (u y₁)) = padicParity 2 (QuotientGroup.mk (u y₂)) := by
      rw [(hr_y y₁).1, (hr_y y₂).1]
    have hpar7 : padicParity 7 (QuotientGroup.mk (u y₁)) = padicParity 7 (QuotientGroup.mk (u y₂)) := by
      rw [(hr_y y₁).2.1, (hr_y y₂).2.1]
    have hpar5 : padicParity 5 (QuotientGroup.mk (u y₁)) = padicParity 5 (QuotientGroup.mk (u y₂)) := by
      rw [(hr_y y₁).2.2, (hr_y y₂).2.2, hpar17, hpar97, hpar173, hpar79873]
    let v : ℚˣ := (u y₁)⁻¹ * u y₂
    have hv_pos : 0 < (v : ℚ) := by
      obtain ⟨Q₁, hQ₁⟩ := y₁.2; obtain ⟨Q₂, hQ₂⟩ := y₂.2
      have hpos1 : (QuotientGroup.mk (u y₁) : SqClass) =
          QuotientGroup.mk (Units.mk0 (alphaDual 797507543735 Q₁) (alphaDual_ne_zero _ _)) := by
        rw [hu y₁, ← hQ₁]; rfl
      have hpos2 : (QuotientGroup.mk (u y₂) : SqClass) =
          QuotientGroup.mk (Units.mk0 (alphaDual 797507543735 Q₂) (alphaDual_ne_zero _ _)) := by
        rw [hu y₂, ← hQ₂]; rfl
      have hpos_u : ∀ (y : ℚˣ) (Q : (EnDual (797507543735 : ℚ)).toAffine.Point),
          (QuotientGroup.mk y : SqClass) = QuotientGroup.mk (Units.mk0 (alphaDual 797507543735 Q) (alphaDual_ne_zero _ _)) →
          0 < (y : ℚ) := by
        intro y Q hy
        rw [quotient_mk_eq_iff_sqEquiv] at hy
        obtain ⟨r, hr0, hr⟩ := hy
        rw [Units.val_mk0] at hr
        rw [hr]
        exact mul_pos (alphaDual_pos 797507543735 hnQ Q) (sq_pos_of_ne_zero hr0)
      exact mul_pos (by simpa using inv_pos.mpr (hpos_u (u y₁) Q₁ hpos1)) (hpos_u (u y₂) Q₂ hpos2)
    have hv_even : ∀ r : ℕ, r.Prime → Even (padicValRat r (v : ℚ)) := by
      intro r hr
      rw [← padicParity_mk_eq_one_iff hr]
      have hmul : padicParity r (QuotientGroup.mk v) =
          (padicParity r (QuotientGroup.mk (u y₁)))⁻¹ * padicParity r (QuotientGroup.mk (u y₂)) := by
        rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv]
      rw [hmul]
      by_cases hr2 : r = 2
      · subst hr2; rw [hpar2, inv_mul_cancel]
      · by_cases hr5 : r = 5
        · subst hr5; rw [hpar5, inv_mul_cancel]
        · by_cases hr7 : r = 7
          · subst hr7; rw [hpar7, inv_mul_cancel]
          · by_cases hr17 : r = 17
            · subst hr17; rw [hpar17, inv_mul_cancel]
            · by_cases hr97 : r = 97
              · subst hr97; rw [hpar97, inv_mul_cancel]
              · by_cases hr173 : r = 173
                · subst hr173; rw [hpar173, inv_mul_cancel]
                · by_cases hr79873 : r = 79873
                  · subst hr79873; rw [hpar79873, inv_mul_cancel]
                  · obtain ⟨Q₁, hQ₁⟩ := y₁.2; obtain ⟨Q₂, hQ₂⟩ := y₂.2
                    have hr_S : r ∉ S := by
                      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨hr2, hr5, hr7, hr17, hr97, hr173, hr79873⟩
                    have hpar_Q : ∀ Q : (EnDual (797507543735 : ℚ)).toAffine.Point,
                        padicParity r (alphaDualHom hnQ Q).toMul = 1 := by
                      intro Q
                      change padicParity r (QuotientGroup.mk _) = 1
                      rw [padicParity_mk_eq_one_iff hr, Units.val_mk0]
                      exact hsupp Q r hr hr_S
                    have h1 := hpar_Q Q₁; have h2 := hpar_Q Q₂
                    rw [hQ₁, ← hu y₁] at h1; rw [hQ₂, ← hu y₂] at h2
                    rw [h1, h2, inv_one, mul_one]
    have hv1 : QuotientGroup.mk v = (1 : SqClass) := sqClass_eq_one_of_pos_even' hv_pos hv_even
    have hu_eq : (QuotientGroup.mk (u y₁) : SqClass) = QuotientGroup.mk (u y₂) := by
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hv1
      exact eq_of_inv_mul_eq_one hv1
    ext1
    exact Additive.toMul.injective ((hu y₁).symm.trans (hu_eq.trans (hu y₂)))
  calc Nat.card (Set.range (alphaDualHom hnQ))
      ≤ Nat.card (Bool × Bool × Bool × Bool) := Nat.card_le_card_of_injective f hf
    _ = 16 := by norm_num [Nat.card_prod]

/-- Exact Mordell–Weil rank of `E_797507543735`: `mwRank 797507543735 = 7`. -/
theorem mwRank_797507543735_eq_seven : mwRank 797507543735 = 7 := by
  have h1 := card_range_alphaHom_797507543735_le_32
  have h2 := card_range_alphaDualHom_797507543735_le_16
  have hbound : 4 * 2 ^ mwRank 797507543735 ≤ 512 := by
    calc 4 * 2 ^ mwRank 797507543735
        ≤ Nat.card (Set.range (alphaHom (by norm_num : (797507543735 : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by norm_num : (797507543735 : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le 797507543735 (by norm_num)
      _ ≤ 32 * 16 := Nat.mul_le_mul h1 h2
      _ = 512 := by norm_num
  have hpow : 2 ^ mwRank 797507543735 ≤ 128 := by omega
  have hle7 : mwRank 797507543735 ≤ 7 := by
    by_contra hgt
    have hge8 : 8 ≤ mwRank 797507543735 := by omega
    have h256 : 256 ≤ 2 ^ mwRank 797507543735 :=
      calc 256 = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ mwRank 797507543735 := Nat.pow_le_pow_right (by norm_num) hge8
    omega
  exact le_antisymm hle7 mwRank_797507543735_ge_seven

theorem twoIsogenyShaBound_797507543735_eq_one :
    twoIsogenyShaBound 797507543735 32 16 = 1 :=
  twoIsogenyShaBound_eq_one_of_lt
    (by rw [mwRank_797507543735_eq_seven]; norm_num)
    (by rw [mwRank_797507543735_eq_seven]; norm_num)

end ExactRankSevenCurve

end Bsd389a1
