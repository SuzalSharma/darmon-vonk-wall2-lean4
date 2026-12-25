import Mathlib.Data.ZMod.Basic
import Bsd389a1.ExactRankFiveCurve
import Bsd389a1.MoreInfiniteRankZeroAndSha

/-!
# Exact Mordell–Weil Rank 6 (`n = 6611719866`)

Proves:
- `mwRank_6611719866_eq_six`: `mwRank 6611719866 = 6`
- `isCongruentNumber_6611719866`: `IsCongruentNumber 6611719866`
- `twoIsogenyShaBound_6611719866_eq_one`: `twoIsogenyShaBound 6611719866 64 4 = 1`
-/

namespace Bsd389a1

open WeierstrassCurve

section ExactRankSixCurve

/-! ### 1. Six Explicit Generators and Lower Bound `6 ≤ mwRank 6611719866` -/

def E6611719866_P1 : (En (6611719866 : ℚ)).toAffine.Point :=
  .some (-2276360665758 / 361) (-1082891002002849864 / 6859)
    (En_nonsingular_of_eq (by norm_num) (by norm_num))

def E6611719866_P2 : (En (6611719866 : ℚ)).toAffine.Point :=
  .some (-10506010595879 / 2500) (-41361992293833667331 / 125000)
    (En_nonsingular_of_eq (by norm_num) (by norm_num))

def E6611719866_P3 : (En (6611719866 : ℚ)).toAffine.Point :=
  .some 15062000442 1660900534642656
    (En_nonsingular_of_eq (by norm_num) (by norm_num))

def E6611719866_P4 : (En (6611719866 : ℚ)).toAffine.Point :=
  .some (-1456085562) (-246100336775712)
    (En_nonsingular_of_eq (by norm_num) (by norm_num))

def E6611719866_Q1 : (EnDual (6611719866 : ℚ)).toAffine.Point :=
  .some 28757182473 5367490017541587
    (EnDual_nonsingular_of_eq (by norm_num) (by norm_num))

def E6611719866_Q2 : (EnDual (6611719866 : ℚ)).toAffine.Point :=
  .some (312907597513 / 4) (177517842557910533 / 8)
    (EnDual_nonsingular_of_eq (by norm_num) (by norm_num))

def E6611719866_P5 : (En (6611719866 : ℚ)).toAffine.Point :=
  phiHatPoint (by norm_num : (6611719866 : ℚ) ≠ 0) E6611719866_Q1

def E6611719866_P6 : (En (6611719866 : ℚ)).toAffine.Point :=
  phiHatPoint (by norm_num : (6611719866 : ℚ) ≠ 0) E6611719866_Q2

private lemma E6611719866_alphaHom_P1 :
    alphaHom (by norm_num : (6611719866 : ℚ) ≠ 0) E6611719866_P1 =
    Additive.ofMul (QuotientGroup.mk (Units.mk0 (-4908478 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  have ha : alpha (6611719866 : ℚ) E6611719866_P1 = -2276360665758 / 361 := by
    simpa [E6611719866_P1] using alpha_some_ne_zero (n := (6611719866 : ℚ))
      (x := -2276360665758 / 361) (y := -1082891002002849864 / 6859) (by norm_num)
      (En_nonsingular_of_eq (by norm_num) (by norm_num))
  rw [ha]; exact ⟨681 / 19, by norm_num, by norm_num⟩

private lemma E6611719866_alphaHom_P2 :
    alphaHom (by norm_num : (6611719866 : ℚ) ≠ 0) E6611719866_P2 =
    Additive.ofMul (QuotientGroup.mk (Units.mk0 (-2454239 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  have ha : alpha (6611719866 : ℚ) E6611719866_P2 = -10506010595879 / 2500 := by
    simpa [E6611719866_P2] using alpha_some_ne_zero (n := (6611719866 : ℚ))
      (x := -10506010595879 / 2500) (y := -41361992293833667331 / 125000) (by norm_num)
      (En_nonsingular_of_eq (by norm_num) (by norm_num))
  rw [ha]; exact ⟨2069 / 50, by norm_num, by norm_num⟩

private lemma E6611719866_alphaHom_P3 :
    alphaHom (by norm_num : (6611719866 : ℚ) ≠ 0) E6611719866_P3 =
    Additive.ofMul (QuotientGroup.mk (Units.mk0 (1419738 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  have ha : alpha (6611719866 : ℚ) E6611719866_P3 = 15062000442 := by
    simpa [E6611719866_P3] using alpha_some_ne_zero (n := (6611719866 : ℚ))
      (x := 15062000442) (y := 1660900534642656) (by norm_num)
      (En_nonsingular_of_eq (by norm_num) (by norm_num))
  rw [ha]; exact ⟨103, by norm_num, by norm_num⟩

private lemma E6611719866_alphaHom_P4 :
    alphaHom (by norm_num : (6611719866 : ℚ) ≠ 0) E6611719866_P4 =
    Additive.ofMul (QuotientGroup.mk (Units.mk0 (-866202 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  have ha : alpha (6611719866 : ℚ) E6611719866_P4 = -1456085562 := by
    simpa [E6611719866_P4] using alpha_some_ne_zero (n := (6611719866 : ℚ))
      (x := -1456085562) (y := -246100336775712) (by norm_num)
      (En_nonsingular_of_eq (by norm_num) (by norm_num))
  rw [ha]; exact ⟨41, by norm_num, by norm_num⟩

private lemma E6611719866_alphaHom_P5 :
    alphaHom (by norm_num : (6611719866 : ℚ) ≠ 0) E6611719866_P5 = 0 :=
  phiHatPoint_mem_ker_alphaHom (by norm_num : (6611719866 : ℚ) ≠ 0) E6611719866_Q1

private lemma E6611719866_alphaHom_P6 :
    alphaHom (by norm_num : (6611719866 : ℚ) ≠ 0) E6611719866_P6 = 0 :=
  phiHatPoint_mem_ker_alphaHom (by norm_num : (6611719866 : ℚ) ≠ 0) E6611719866_Q2

private lemma E6611719866_betaHom_P5 :
    betaHom (by norm_num : (6611719866 : ℚ) ≠ 0) E6611719866_P5 =
    Additive.ofMul (QuotientGroup.mk (Units.mk0 (7633 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  dsimp only [E6611719866_P5, E6611719866_Q1, phiHatPoint]
  split_ifs with hX
  · norm_num at hX
  · have hx_ne : phiHatX 6611719866 28757182473 5367490017541587 ≠ 6611719866 := by
      unfold phiHatX; norm_num
    rw [beta_some_ne_n hx_ne]
    refine ⟨(28757182473 - 2 * 6611719866) / (2 * 28757182473) * 1941, by norm_num, ?_⟩
    unfold phiHatX; norm_num

private lemma E6611719866_betaHom_P6 :
    betaHom (by norm_num : (6611719866 : ℚ) ≠ 0) E6611719866_P6 =
    Additive.ofMul (QuotientGroup.mk (Units.mk0 (4657 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  dsimp only [E6611719866_P6, E6611719866_Q2, phiHatPoint]
  split_ifs with hX
  · norm_num at hX
  · have hx_ne : phiHatX 6611719866 (312907597513 / 4) (177517842557910533 / 8) ≠ 6611719866 := by
      unfold phiHatX; norm_num
    rw [beta_some_ne_n hx_ne]
    refine ⟨(312907597513 / 4 - 2 * 6611719866) / (2 * (312907597513 / 4)) * (8197 / 2), by norm_num, ?_⟩
    unfold phiHatX; norm_num

private lemma padicParity_int_eq_one_of_not_dvd {p : ℕ} (hp : p.Prime) {m : ℤ}
    (hm : m ≠ 0) (hnd : ¬ (p : ℤ) ∣ m) :
    padicParity p (QuotientGroup.mk (Units.mk0 (m : ℚ) (by exact_mod_cast hm))) = 1 := by
  rw [padicParity_mk_eq_one_iff hp, Units.val_mk0]
  simpa using (padicValRat_int_zero_of_not_dvd' hp hnd ▸ ⟨0, rfl⟩ : Even (padicValRat p (m : ℚ)))

private lemma padicParity_prime_ne_one {p : ℕ} (hp : p.Prime) :
    padicParity p (QuotientGroup.mk (Units.mk0 (p : ℚ) (by exact_mod_cast hp.ne_zero))) ≠ 1 := by
  intro h
  rw [padicParity_mk_eq_one_iff hp, Units.val_mk0, padicValRat_prime_self' hp] at h
  obtain ⟨k, hk⟩ := h; omega

private lemma zmod2_cases (y : ZMod 2) : y = 0 ∨ y = 1 := by
  fin_cases y
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma mul_zmod2_cases (a : Multiplicative (ZMod 2)) :
    a = 1 ∨ a = Multiplicative.ofAdd 1 := by
  rcases zmod2_cases (Multiplicative.toAdd a) with h | h
  · left; exact Multiplicative.toAdd.injective h
  · right; exact Multiplicative.toAdd.injective h

private lemma mul_toAdd_mul (x y : Multiplicative (ZMod 2)) :
    Multiplicative.toAdd (x * y) = Multiplicative.toAdd x + Multiplicative.toAdd y := rfl

private lemma mul_toAdd_one :
    Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 := rfl

private lemma mul_zmod2_eq_of_decide_eq (a b : Multiplicative (ZMod 2))
    (h : decide (a = 1) = decide (b = 1)) : a = b := by
  rcases mul_zmod2_cases a with rfl | rfl <;> rcases mul_zmod2_cases b with rfl | rfl
  · rfl
  · exfalso; simp at h
  · exfalso; simp at h
  · rfl

private lemma padicParity_toAdd_ne_one {a : Multiplicative (ZMod 2)} (ha : a ≠ 1) :
    Multiplicative.toAdd a = 1 := by
  rcases mul_zmod2_cases a with rfl | rfl
  · exact absurd rfl ha
  · rfl

private lemma padicParity_toAdd_eq_one {a : Multiplicative (ZMod 2)} (ha : a = 1) :
    Multiplicative.toAdd a = 0 := by
  subst ha; rfl

private lemma padicParity_int_one {p : ℕ} (hp : p.Prime) (m : ℤ) (hm : m ≠ 0) (hnd : ¬ (p : ℤ) ∣ m) :
    Multiplicative.toAdd (padicParity p (QuotientGroup.mk (Units.mk0 (m : ℚ) (Int.cast_ne_zero.mpr hm)))) = 0 := by
  rw [padicParity_int_eq_one_of_not_dvd hp hm hnd]; rfl

private lemma padicValRat_int_eq_one {p : ℕ} (hp : p.Prime) {a b : ℤ} (hb0 : b ≠ 0)
    (hab : a = (p : ℤ) * b) (hnd : ¬ (p : ℤ) ∣ b) :
    padicValRat p (a : ℚ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [hab, Int.cast_mul, Int.cast_natCast,
      padicValRat.mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hb0),
      padicValRat_prime_self' hp, padicValRat_int_zero_of_not_dvd' hp hnd, add_zero]

private lemma sqClass_eq_imp_padicValRat_even_iff {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (QuotientGroup.mk (Units.mk0 x hx) : SqClass) = QuotientGroup.mk (Units.mk0 y hy)) :
    Even (padicValRat p x) ↔ Even (padicValRat p y) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0] at h
  obtain ⟨c, hc0, hxy⟩ := h
  rw [hxy, padicValRat.mul hy (pow_ne_zero 2 hc0), padicValRat.pow]
  simp [Int.even_add]

private lemma sep_by_two_primes {Q : (En (6611719866 : ℚ)).toAffine.Point} {x : ℚ} (hx : x ≠ 0)
    (hQ : alphaHom (by norm_num : (6611719866 : ℚ) ≠ 0) Q = Additive.ofMul (QuotientGroup.mk (Units.mk0 x hx)))
    {p₁ p₂ : ℕ} (hp1 : Nat.Prime p₁) (hp2 : Nat.Prime p₂)
    (h1 : ¬ Even (padicValRat p₁ x)) (h2 : Even (padicValRat p₂ x))
    (h2d : (p₂ : ℤ) ∣ 6611719866) (h2n : ¬ (p₂ : ℤ) ^ 2 ∣ 6611719866) :
    let hnQ : (6611719866 : ℚ) ≠ 0 := by norm_num
    alphaHom hnQ Q ≠ 0 ∧
    alphaHom hnQ Q ≠ alphaHom hnQ (.some 0 0 (En_nonsingular_of_eq hnQ (by ring))) ∧
    alphaHom hnQ Q ≠ alphaHom hnQ (.some 6611719866 0 (En_nonsingular_of_eq hnQ (by ring))) ∧
    alphaHom hnQ Q ≠ alphaHom hnQ (.some (-6611719866) 0 (En_nonsingular_of_eq hnQ (by ring))) := by
  intro hnQ
  have hneq_mk : ∀ {R : (En (6611719866 : ℚ)).toAffine.Point} {y : ℚ} (hy : y ≠ 0),
      alphaHom hnQ R = Additive.ofMul (QuotientGroup.mk (Units.mk0 y hy)) →
      (∀ p, Nat.Prime p → ¬ (Even (padicValRat p x) ↔ Even (padicValRat p y)) →
        alphaHom hnQ Q ≠ alphaHom hnQ R) := by
    intro R y hy hR p hp hdiff heq
    rw [hQ, hR] at heq
    exact hdiff (sqClass_eq_imp_padicValRat_even_iff hp hx hy (congrArg Additive.toMul heq))
  have h_n_odd : ¬ Even (padicValRat p₂ (6611719866 : ℚ)) := by
    obtain ⟨k, hk⟩ := h2d
    have hk0 : k ≠ 0 := fun h => by norm_num [h] at hk
    have hpk : ¬ (p₂ : ℤ) ∣ k := fun h => h2n (by rw [hk, pow_two]; exact mul_dvd_mul_left _ h)
    have hv := padicValRat_int_eq_one hp2 hk0 hk hpk
    rw [Int.cast_ofNat] at hv; rw [hv]; decide
  have h_negn_odd : ¬ Even (padicValRat p₂ (-6611719866 : ℚ)) := by
    have : Fact p₂.Prime := ⟨hp2⟩
    rw [padicValRat.neg]; exact h_n_odd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    rw [hQ] at h0
    have h1eq : (QuotientGroup.mk (Units.mk0 x hx) : SqClass) = QuotientGroup.mk (Units.mk0 (1 : ℚ) (by norm_num)) := by
      have := congrArg Additive.toMul h0
      simpa using this
    have hev := (sqClass_eq_imp_padicValRat_even_iff hp1 hx (by norm_num) h1eq).mpr (by simp)
    exact h1 hev
  · apply hneq_mk (y := -1) (by norm_num)
    · apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext
      exact alpha_some_zero (6611719866 : ℚ) 0 (En_nonsingular_of_eq hnQ (by ring))
    · exact hp1
    · intro hiff; apply h1; exact hiff.mpr (by simp)
  · apply hneq_mk (y := 6611719866) (by norm_num)
    · apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext
      exact alpha_some_ne_zero (n := (6611719866 : ℚ)) (x := 6611719866) (y := 0) (by norm_num)
        (En_nonsingular_of_eq hnQ (by ring))
    · exact hp2
    · intro hiff; exact h_n_odd (hiff.mp h2)
  · apply hneq_mk (y := -6611719866) (by norm_num)
    · apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext
      exact alpha_some_ne_zero (n := (6611719866 : ℚ)) (x := -6611719866) (y := 0) (by norm_num)
        (En_nonsingular_of_eq hnQ (by ring))
    · exact hp2
    · intro hiff; exact h_negn_odd (hiff.mp h2)

theorem E6611719866_linearIndependent :
    LinearIndependent ℤ ![E6611719866_P1, E6611719866_P2, E6611719866_P3,
      E6611719866_P4, E6611719866_P5, E6611719866_P6] := by
  have hn : (0 : ℤ) < 6611719866 := by norm_num
  have hnQ : (6611719866 : ℚ) ≠ 0 := by norm_num
  refine linearIndependent_of_deltaHom_descent hn
    ![E6611719866_P1, E6611719866_P2, E6611719866_P3,
      E6611719866_P4, E6611719866_P5, E6611719866_P6] ?_
  intro e he01 he_ne
  set Q := ∑ i : Fin 6, e i • ![E6611719866_P1, E6611719866_P2, E6611719866_P3,
    E6611719866_P4, E6611719866_P5, E6611719866_P6] i
  have hαQ : alphaHom hnQ Q =
      e 0 • alphaHom hnQ E6611719866_P1 + e 1 • alphaHom hnQ E6611719866_P2 +
      e 2 • alphaHom hnQ E6611719866_P3 + e 3 • alphaHom hnQ E6611719866_P4 := by
    dsimp only [Q]
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_add, map_zsmul, E6611719866_alphaHom_P5, E6611719866_alphaHom_P6, zsmul_zero, add_zero]
  by_cases h14 : e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0
  · rcases h14 with ⟨he0, he1, he2, he3⟩
    have hα0 : alphaHom hnQ Q = 0 := by rw [hαQ, he0, he1, he2, he3]; simp
    let T0 : (En (6611719866 : ℚ)).toAffine.Point := .some 0 0 (En_nonsingular_of_eq hnQ (by ring))
    let T1 : (En (6611719866 : ℚ)).toAffine.Point := .some 6611719866 0 (En_nonsingular_of_eq hnQ (by ring))
    let T2 : (En (6611719866 : ℚ)).toAffine.Point := .some (-6611719866) 0 (En_nonsingular_of_eq hnQ (by ring))
    have hα_ne_T0 : alphaHom hnQ Q ≠ alphaHom hnQ T0 := by
      rw [hα0]
      intro heq
      have hR : alphaHom hnQ T0 = Additive.ofMul (QuotientGroup.mk (Units.mk0 (-1 : ℚ) (by norm_num))) := by
        apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext
        exact alpha_some_zero (6611719866 : ℚ) 0 (En_nonsingular_of_eq hnQ (by ring))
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
      have hR : alphaHom hnQ T1 = Additive.ofMul (QuotientGroup.mk (Units.mk0 (6611719866 : ℚ) (by norm_num))) := by
        apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext
        exact alpha_some_ne_zero (n := (6611719866 : ℚ)) (x := 6611719866) (y := 0) (by norm_num)
          (En_nonsingular_of_eq hnQ (by ring))
      rw [hR] at heq
      have h1 : (QuotientGroup.mk (Units.mk0 (1 : ℚ) (by norm_num)) : SqClass) =
          QuotientGroup.mk (Units.mk0 (6611719866 : ℚ) (by norm_num)) := by
        rw [show (Units.mk0 (1 : ℚ) (by norm_num) : ℚˣ) = 1 from Units.ext rfl, QuotientGroup.mk_one]
        exact congrArg Additive.toMul heq
      have hev := (sqClass_eq_imp_padicValRat_even_iff Nat.prime_two (by norm_num) (by norm_num) h1).mp (by simp)
      have hv : padicValRat 2 (6611719866 : ℚ) = 1 := by
        simpa using padicValRat_int_eq_one Nat.prime_two (a := 6611719866) (b := 3305859933)
          (by norm_num) (by norm_num) (by norm_num)
      rw [hv] at hev; norm_num at hev
    have hα_ne_T2 : alphaHom hnQ Q ≠ alphaHom hnQ T2 := by
      rw [hα0]
      intro heq
      have hR : alphaHom hnQ T2 = Additive.ofMul (QuotientGroup.mk (Units.mk0 (-6611719866 : ℚ) (by norm_num))) := by
        apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext
        exact alpha_some_ne_zero (n := (6611719866 : ℚ)) (x := -6611719866) (y := 0) (by norm_num)
          (En_nonsingular_of_eq hnQ (by ring))
      rw [hR] at heq
      have h1 : (QuotientGroup.mk (Units.mk0 (1 : ℚ) (by norm_num)) : SqClass) =
          QuotientGroup.mk (Units.mk0 (-6611719866 : ℚ) (by norm_num)) := by
        rw [show (Units.mk0 (1 : ℚ) (by norm_num) : ℚˣ) = 1 from Units.ext rfl, QuotientGroup.mk_one]
        exact congrArg Additive.toMul heq
      have hev := (sqClass_eq_imp_padicValRat_even_iff Nat.prime_two (by norm_num) (by norm_num) h1).mp (by simp)
      have hv : padicValRat 2 (-6611719866 : ℚ) = 1 := by
        simpa using padicValRat_int_eq_one Nat.prime_two (a := -6611719866) (b := -3305859933)
          (by norm_num) (by norm_num) (by norm_num)
      rw [hv] at hev; norm_num at hev
    have hβQ : betaHom hnQ Q =
        e 4 • Additive.ofMul (QuotientGroup.mk (Units.mk0 (7633 : ℚ) (by norm_num))) +
        e 5 • Additive.ofMul (QuotientGroup.mk (Units.mk0 (4657 : ℚ) (by norm_num))) := by
      dsimp only [Q]
      simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        he0, he1, he2, he3, zero_zsmul, zero_add, map_add, map_zsmul,
        E6611719866_betaHom_P5, E6611719866_betaHom_P6]
    have h45_ne : e 4 ≠ 0 ∨ e 5 ≠ 0 := by
      by_contra h
      push_neg at h
      apply he_ne
      ext i; fin_cases i <;> simp [he0, he1, he2, he3, h.1, h.2]
    have hβ_ne0 : betaHom hnQ Q ≠ 0 := by
      intro h0
      have hβ_even : ∀ p : ℕ, p.Prime → Even (padicValRat p (beta 6611719866 Q)) := by
        intro p hp
        have h1 : (QuotientGroup.mk (Units.mk0 (beta 6611719866 Q) (beta_ne_zero _ _)) : SqClass) =
            QuotientGroup.mk (Units.mk0 (1 : ℚ) (by norm_num)) := by
          rw [show (Units.mk0 (1 : ℚ) (by norm_num) : ℚˣ) = 1 from Units.ext rfl, QuotientGroup.mk_one]
          exact congrArg Additive.toMul h0
        exact (sqClass_eq_imp_padicValRat_even_iff hp (beta_ne_zero _ _) (by norm_num) h1).mpr (by simp)
      have hβ_eq : (QuotientGroup.mk (Units.mk0 (beta 6611719866 Q) (beta_ne_zero _ _)) : SqClass) =
          (betaHom hnQ Q).toMul := rfl
      rcases he01 4 with he4 | he4 <;> rcases he01 5 with he5 | he5
      · exact h45_ne.elim (fun h => h he4) (fun h => h he5)
      · rw [hβQ, he4, he5, zero_zsmul, one_zsmul, zero_add] at hβ_eq
        have hev := (sqClass_eq_imp_padicValRat_even_iff (by norm_num : Nat.Prime 4657)
          (beta_ne_zero _ _) (by norm_num) hβ_eq).mp (hβ_even 4657 (by norm_num))
        have hv : padicValRat 4657 (4657 : ℚ) = 1 := by
          simpa using padicValRat_int_eq_one (by norm_num) (a := 4657) (b := 1) (by norm_num) (by norm_num) (by norm_num)
        rw [hv] at hev; norm_num at hev
      · rw [hβQ, he4, he5, one_zsmul, zero_zsmul, add_zero] at hβ_eq
        have hev := (sqClass_eq_imp_padicValRat_even_iff (by norm_num : Nat.Prime 17)
          (beta_ne_zero _ _) (by norm_num) hβ_eq).mp (hβ_even 17 (by norm_num))
        have hv : padicValRat 17 (7633 : ℚ) = 1 := by
          simpa using padicValRat_int_eq_one (by norm_num) (a := 7633) (b := 449) (by norm_num) (by norm_num) (by norm_num)
        rw [hv] at hev; norm_num at hev
      · rw [hβQ, he4, he5, one_zsmul, one_zsmul] at hβ_eq
        have hmul : Additive.toMul ((Additive.ofMul (QuotientGroup.mk (Units.mk0 (7633 : ℚ) (by norm_num))) : Additive SqClass) +
            (Additive.ofMul (QuotientGroup.mk (Units.mk0 (4657 : ℚ) (by norm_num))) : Additive SqClass)) =
            QuotientGroup.mk (Units.mk0 (7633 * 4657 : ℚ) (by norm_num)) := by
          rw [toMul_add, toMul_ofMul, toMul_ofMul, ← QuotientGroup.mk_mul]
          congr 1; ext; norm_num
        rw [hmul] at hβ_eq
        have hev := (sqClass_eq_imp_padicValRat_even_iff (by norm_num : Nat.Prime 17)
          (beta_ne_zero _ _) (by norm_num) hβ_eq).mp (hβ_even 17 (by norm_num))
        have hv : padicValRat 17 (7633 * 4657 : ℚ) = 1 := by
          rw [show (7633 * 4657 : ℚ) = ((7633 * 4657 : ℤ) : ℚ) from by norm_num]
          exact padicValRat_int_eq_one (by norm_num : Nat.Prime 17) (a := 7633 * 4657) (b := 449 * 4657)
            (by norm_num) (by norm_num) (by norm_num)
        rw [hv] at hev; norm_num at hev
    refine ⟨fun h => hβ_ne0 (congrArg Prod.snd h),
            fun h => hα_ne_T0 (congrArg Prod.fst h),
            fun h => hα_ne_T1 (congrArg Prod.fst h),
            fun h => hα_ne_T2 (congrArg Prod.fst h)⟩
  · have hα_prod : ∀ x : ℚ, ∀ hx : x ≠ 0,
        alphaHom hnQ Q = Additive.ofMul (QuotientGroup.mk (Units.mk0 x hx)) →
        (∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ → ¬ Even (padicValRat p₁ x) →
          Even (padicValRat p₂ x) → (p₂ : ℤ) ∣ 6611719866 → ¬ (p₂ : ℤ) ^ 2 ∣ 6611719866 →
          deltaHom hnQ Q ≠ 0 ∧
          deltaHom hnQ Q ≠ deltaHom hnQ (.some 0 0 (En_nonsingular_of_eq hnQ (by ring))) ∧
          deltaHom hnQ Q ≠ deltaHom hnQ (.some 6611719866 0 (En_nonsingular_of_eq hnQ (by ring))) ∧
          deltaHom hnQ Q ≠ deltaHom hnQ (.some (-6611719866) 0 (En_nonsingular_of_eq hnQ (by ring)))) := by
      intro x hx hQx p1 p2 hp1 hp2 h1 h2 h2d h2n
      have hs := sep_by_two_primes hx hQx hp1 hp2 h1 h2 h2d h2n
      exact ⟨fun h => hs.1 (congrArg Prod.fst h),
             fun h => hs.2.1 (congrArg Prod.fst h),
             fun h => hs.2.2.1 (congrArg Prod.fst h),
             fun h => hs.2.2.2 (congrArg Prod.fst h)⟩
    have hp2 : Nat.Prime 2 := Nat.prime_two
    have hp3 : Nat.Prime 3 := by norm_num
    have hp17 : Nat.Prime 17 := by norm_num
    have hp449 : Nat.Prime 449 := by norm_num
    have hp4657 : Nat.Prime 4657 := by norm_num
    have ofMul_mk_add : ∀ {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0),
        (Additive.ofMul (QuotientGroup.mk (Units.mk0 x hx)) : Additive SqClass) +
        (Additive.ofMul (QuotientGroup.mk (Units.mk0 y hy)) : Additive SqClass) =
        Additive.ofMul (QuotientGroup.mk (Units.mk0 (x * y) (mul_ne_zero hx hy))) := by
      intro x y hx hy
      rw [← ofMul_mul, ← QuotientGroup.mk_mul]; congr 2; exact Units.ext rfl
    rcases he01 0 with h0 | h0 <;> rcases he01 1 with h1 | h1 <;>
      rcases he01 2 with h2 | h2 <;> rcases he01 3 with h3 | h3
    · exfalso; exact h14 ⟨h0, h1, h2, h3⟩
    · refine hα_prod ((-866202 : ℤ) : ℚ) (by norm_num) (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P4]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        2 17 hp2 hp17 (by rw [padicValRat_int_eq_one hp2 (a := -866202) (b := -433101) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by rw [padicValRat_int_zero_of_not_dvd' hp17 (m := -866202) (by norm_num)]; exact ⟨0, rfl⟩)
        (by norm_num) (by norm_num)
    · refine hα_prod ((1419738 : ℤ) : ℚ) (by norm_num) (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P3]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        2 4657 hp2 hp4657 (by rw [padicValRat_int_eq_one hp2 (a := 1419738) (b := 709869) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by rw [padicValRat_int_zero_of_not_dvd' hp4657 (m := 1419738) (by norm_num)]; exact ⟨0, rfl⟩)
        (by norm_num) (by norm_num)
    · refine hα_prod ((1419738 * -866202 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P3, E6611719866_alphaHom_P4, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        17 2 hp17 hp2
        (by rw [padicValRat_int_eq_one hp17 (a := 1419738 * -866202) (b := 83514 * -866202) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by have : Fact (Nat.Prime 2) := ⟨hp2⟩; rw [Int.cast_mul, padicValRat.mul (by norm_num) (by norm_num), padicValRat_int_eq_one hp2 (a := 1419738) (b := 709869) (by norm_num) (by norm_num) (by norm_num), padicValRat_int_eq_one hp2 (a := -866202) (b := -433101) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-2454239 : ℤ) : ℚ) (by norm_num) (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P2]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        17 2 hp17 hp2 (by rw [padicValRat_int_eq_one hp17 (a := -2454239) (b := -144367) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by rw [padicValRat_int_zero_of_not_dvd' hp2 (m := -2454239) (by norm_num)]; exact ⟨0, rfl⟩)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-2454239 * -866202 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P2, E6611719866_alphaHom_P4, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        2 449 hp2 hp449
        (by rw [padicValRat_int_eq_one hp2 (a := -2454239 * -866202) (b := -2454239 * -433101) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by rw [padicValRat_int_zero_of_not_dvd' hp449 (m := -2454239 * -866202) (by norm_num)]; exact ⟨0, rfl⟩)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-2454239 * 1419738 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P2, E6611719866_alphaHom_P3, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        2 17 hp2 hp17
        (by rw [padicValRat_int_eq_one hp2 (a := -2454239 * 1419738) (b := -2454239 * 709869) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by have : Fact (Nat.Prime 17) := ⟨hp17⟩; rw [Int.cast_mul, padicValRat.mul (by norm_num) (by norm_num), padicValRat_int_eq_one hp17 (a := -2454239) (b := -144367) (by norm_num) (by norm_num) (by norm_num), padicValRat_int_eq_one hp17 (a := 1419738) (b := 83514) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-2454239 * 1419738 * -866202 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P2, E6611719866_alphaHom_P3, E6611719866_alphaHom_P4, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        449 3 hp449 hp3
        (by rw [padicValRat_int_eq_one hp449 (a := -2454239 * 1419738 * -866202) (b := -2454239 * 3162 * -866202) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by have : Fact (Nat.Prime 3) := ⟨hp3⟩; rw [Int.cast_mul, Int.cast_mul, padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), padicValRat_int_zero_of_not_dvd' hp3 (m := -2454239) (by norm_num), padicValRat_int_eq_one hp3 (a := 1419738) (b := 473246) (by norm_num) (by norm_num) (by norm_num), padicValRat_int_eq_one hp3 (a := -866202) (b := -288734) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-4908478 : ℤ) : ℚ) (by norm_num) (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P1]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        2 3 hp2 hp3 (by rw [padicValRat_int_eq_one hp2 (a := -4908478) (b := -2454239) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by rw [padicValRat_int_zero_of_not_dvd' hp3 (m := -4908478) (by norm_num)]; exact ⟨0, rfl⟩)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-4908478 * -866202 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P1, E6611719866_alphaHom_P4, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        3 2 hp3 hp2
        (by rw [padicValRat_int_eq_one hp3 (a := -4908478 * -866202) (b := -4908478 * -288734) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by have : Fact (Nat.Prime 2) := ⟨hp2⟩; rw [Int.cast_mul, padicValRat.mul (by norm_num) (by norm_num), padicValRat_int_eq_one hp2 (a := -4908478) (b := -2454239) (by norm_num) (by norm_num) (by norm_num), padicValRat_int_eq_one hp2 (a := -866202) (b := -433101) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-4908478 * 1419738 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P1, E6611719866_alphaHom_P3, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        3 2 hp3 hp2
        (by rw [padicValRat_int_eq_one hp3 (a := -4908478 * 1419738) (b := -4908478 * 473246) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by have : Fact (Nat.Prime 2) := ⟨hp2⟩; rw [Int.cast_mul, padicValRat.mul (by norm_num) (by norm_num), padicValRat_int_eq_one hp2 (a := -4908478) (b := -2454239) (by norm_num) (by norm_num) (by norm_num), padicValRat_int_eq_one hp2 (a := 1419738) (b := 709869) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-4908478 * 1419738 * -866202 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P1, E6611719866_alphaHom_P3, E6611719866_alphaHom_P4, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        449 3 hp449 hp3
        (by rw [padicValRat_int_eq_one hp449 (a := -4908478 * 1419738 * -866202) (b := -4908478 * 3162 * -866202) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by have : Fact (Nat.Prime 3) := ⟨hp3⟩; rw [Int.cast_mul, Int.cast_mul, padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), padicValRat_int_zero_of_not_dvd' hp3 (m := -4908478) (by norm_num), padicValRat_int_eq_one hp3 (a := 1419738) (b := 473246) (by norm_num) (by norm_num) (by norm_num), padicValRat_int_eq_one hp3 (a := -866202) (b := -288734) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-4908478 * -2454239 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P1, E6611719866_alphaHom_P2, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        2 3 hp2 hp3
        (by rw [padicValRat_int_eq_one hp2 (a := -4908478 * -2454239) (b := -2454239 * -2454239) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by rw [padicValRat_int_zero_of_not_dvd' hp3 (m := -4908478 * -2454239) (by norm_num)]; exact ⟨0, rfl⟩)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-4908478 * -2454239 * -866202 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P1, E6611719866_alphaHom_P2, E6611719866_alphaHom_P4, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        3 17 hp3 hp17
        (by rw [padicValRat_int_eq_one hp3 (a := -4908478 * -2454239 * -866202) (b := -4908478 * -2454239 * -288734) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by have : Fact (Nat.Prime 17) := ⟨hp17⟩; rw [Int.cast_mul, Int.cast_mul, padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), padicValRat_int_eq_one hp17 (a := -4908478) (b := -288734) (by norm_num) (by norm_num) (by norm_num), padicValRat_int_eq_one hp17 (a := -2454239) (b := -144367) (by norm_num) (by norm_num) (by norm_num), padicValRat_int_zero_of_not_dvd' hp17 (m := -866202) (by norm_num)]; decide)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-4908478 * -2454239 * 1419738 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P1, E6611719866_alphaHom_P2, E6611719866_alphaHom_P3, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        3 4657 hp3 hp4657
        (by rw [padicValRat_int_eq_one hp3 (a := -4908478 * -2454239 * 1419738) (b := -4908478 * -2454239 * 473246) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by have : Fact (Nat.Prime 4657) := ⟨hp4657⟩; rw [Int.cast_mul, Int.cast_mul, padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), padicValRat_int_eq_one hp4657 (a := -4908478) (b := -1054) (by norm_num) (by norm_num) (by norm_num), padicValRat_int_eq_one hp4657 (a := -2454239) (b := -527) (by norm_num) (by norm_num) (by norm_num), padicValRat_int_zero_of_not_dvd' hp4657 (m := 1419738) (by norm_num)]; decide)
        (by norm_num) (by norm_num)
    · refine hα_prod ((-4908478 * -2454239 * 1419738 * -866202 : ℤ) : ℚ) (by norm_num)
        (by rw [hαQ, h0, h1, h2, h3]; simp only [zero_zsmul, one_zsmul, zero_add, add_zero, E6611719866_alphaHom_P1, E6611719866_alphaHom_P2, E6611719866_alphaHom_P3, E6611719866_alphaHom_P4, ofMul_mk_add]; apply congrArg Additive.ofMul; apply congrArg QuotientGroup.mk; ext; norm_num)
        449 3 hp449 hp3
        (by rw [padicValRat_int_eq_one hp449 (a := -4908478 * -2454239 * 1419738 * -866202) (b := -4908478 * -2454239 * 3162 * -866202) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by have : Fact (Nat.Prime 3) := ⟨hp3⟩; rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), padicValRat_int_zero_of_not_dvd' hp3 (m := -4908478) (by norm_num), padicValRat_int_zero_of_not_dvd' hp3 (m := -2454239) (by norm_num), padicValRat_int_eq_one hp3 (a := 1419738) (b := 473246) (by norm_num) (by norm_num) (by norm_num), padicValRat_int_eq_one hp3 (a := -866202) (b := -288734) (by norm_num) (by norm_num) (by norm_num)]; decide)
        (by norm_num) (by norm_num)

private lemma mwRank_6611719866_ge_six : 6 ≤ mwRank 6611719866 := by
  have : Module.Finite ℤ ((En (6611719866 : ℚ)).toAffine.Point) :=
    Module.Finite.iff_addGroup_fg.mpr (mordell_weil 6611719866 (by norm_num))
  simpa [mwRank] using E6611719866_linearIndependent.fintype_card_le_finrank

theorem isCongruentNumber_6611719866 : IsCongruentNumber 6611719866 := by
  rw [congruent_iff_exists_non_two_torsion 6611719866 (by norm_num)]
  exact ⟨E6611719866_P1, fun h2 => by
    have h0 : (2 : ℤ) • E6611719866_P1 = 0 := by simpa [two_zsmul] using h2
    have hcoeff := (Fintype.linearIndependent_iff.mp E6611719866_linearIndependent)
      (![2, 0, 0, 0, 0, 0] : Fin 6 → ℤ)
      (by simp [Fin.sum_univ_six, h0]) 0
    norm_num at hcoeff⟩

lemma dvd_prod_primes_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∀ {d : ℕ}, d ∣ ∏ p ∈ S, p → d = ∏ p ∈ S, if p ∣ d then p else 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro d hd
    simp only [Finset.prod_empty] at hd ⊢
    exact Nat.dvd_one.mp hd
  | @insert p s hps ih =>
    intro d hd
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps] at hd ⊢
    by_cases hpd : p ∣ d
    · obtain ⟨d', rfl⟩ := hpd
      have hd' : d' ∣ ∏ q ∈ s, q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
      have ih' := ih hs hd'
      rw [if_pos (dvd_mul_right p d'), ih']
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqp : q ≠ p := fun h => hps (h ▸ hq)
      have hq_iff : q ∣ p * d' ↔ q ∣ d' :=
        ((hs q hq).coprime_iff_not_dvd.mpr fun hdvd =>
          hqp ((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp hdvd)).dvd_mul_left
      rw [← ih']
      simp only [hq_iff]
    · have hd' : d ∣ ∏ q ∈ s, q :=
        (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
      rw [if_neg hpd, one_mul]
      exact ih hs hd'

private lemma zmod17_sq_mul_fourth_eq_false {a u v : ZMod 17}
    (ha : IsSquare a) (ha0 : a ≠ 0) (hu : a ^ 2 * u ^ 4 = (388924698 : ZMod 17) ^ 2 * v ^ 4) :
    u = 0 ∧ v = 0 := by
  obtain ⟨r, rfl⟩ := ha
  have hr0 : r ≠ 0 := by intro h; apply ha0; rw [h, mul_zero]
  have hcheck : ∀ r u v : ZMod 17, r ≠ 0 →
      (r * r) ^ 2 * u ^ 4 = (388924698 : ZMod 17) ^ 2 * v ^ 4 → u = 0 ∧ v = 0 := by
    decide
  exact hcheck r u v hr0 hu

private lemma zmod17_not_sq3 : ¬ IsSquare (3 : ZMod 17) := by decide
private lemma zmod17_not_sq31 : ¬ IsSquare (31 : ZMod 17) := by decide
private lemma zmod17_not_sq449 : ¬ IsSquare (449 : ZMod 17) := by decide

private lemma zmod17_legendre_of_dvd_388924698 {d0 : ℕ} (hd0 : d0 ∣ 388924698) :
    let e := (if 3 ∣ d0 then 1 else 0) + (if 31 ∣ d0 then 1 else 0) + (if 449 ∣ d0 then 1 else 0)
    (Even e → IsSquare (d0 : ZMod 17)) ∧ (Odd e → ¬ IsSquare (d0 : ZMod 17)) := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  let S : Finset ℕ := {2, 3, 31, 449, 4657}
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hprod : ∏ p ∈ S, p = 388924698 := by decide
  have hd_eq := dvd_prod_primes_eq hS (hprod ▸ hd0)
  have h2_sq : IsSquare (2 : ZMod 17) := ⟨6, rfl⟩
  have h4657_sq : IsSquare (4657 : ZMod 17) := ⟨4, rfl⟩
  have hleg2 : legendreSym 17 (2 : ℤ) = 1 :=
    (legendreSym.eq_one_iff 17 (by decide +revert)).mpr h2_sq
  have hleg4657 : legendreSym 17 (4657 : ℤ) = 1 :=
    (legendreSym.eq_one_iff 17 (by decide +revert)).mpr (by simpa using h4657_sq)
  have hleg3 : legendreSym 17 (3 : ℤ) = -1 := by
    have hne : ((3 : ℤ) : ZMod 17) ≠ 0 := by intro h; have := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 17).mp h; norm_num at this
    rcases legendreSym.eq_one_or_neg_one 17 hne with h | h
    · exact absurd ((legendreSym.eq_one_iff 17 hne).mp h) zmod17_not_sq3
    · exact h
  have hleg31 : legendreSym 17 (31 : ℤ) = -1 := by
    have hne : ((31 : ℤ) : ZMod 17) ≠ 0 := by intro h; have := (ZMod.intCast_zmod_eq_zero_iff_dvd 31 17).mp h; norm_num at this
    rcases legendreSym.eq_one_or_neg_one 17 hne with h | h
    · exact absurd ((legendreSym.eq_one_iff 17 hne).mp h) zmod17_not_sq31
    · exact h
  have hleg449 : legendreSym 17 (449 : ℤ) = -1 := by
    have hne : ((449 : ℤ) : ZMod 17) ≠ 0 := by intro h; have := (ZMod.intCast_zmod_eq_zero_iff_dvd 449 17).mp h; norm_num at this
    rcases legendreSym.eq_one_or_neg_one 17 hne with h | h
    · exact absurd ((legendreSym.eq_one_iff 17 hne).mp h) zmod17_not_sq449
    · exact h
  have hd_leg : legendreSym 17 (d0 : ℤ) =
      (if 3 ∣ d0 then -1 else 1) * (if 31 ∣ d0 then -1 else 1) * (if 449 ∣ d0 then -1 else 1) := by
    conv_lhs => rw [hd_eq]
    simp only [S, Finset.prod_insert (by decide : 2 ∉ ({3, 31, 449, 4657} : Finset ℕ)),
      Finset.prod_insert (by decide : 3 ∉ ({31, 449, 4657} : Finset ℕ)),
      Finset.prod_insert (by decide : 31 ∉ ({449, 4657} : Finset ℕ)),
      Finset.prod_insert (by decide : 449 ∉ ({4657} : Finset ℕ)),
      Finset.prod_singleton, Nat.cast_mul, legendreSym.mul]
    have hl : ∀ (b : Prop) [Decidable b] (p : ℕ),
        legendreSym 17 ((if b then p else 1 : ℕ) : ℤ) = if b then legendreSym 17 (p : ℤ) else 1 := by
      intro b _ p; split_ifs <;> simp
    rw [hl, hl, hl, hl, hl]
    simp only [Nat.cast_ofNat, hleg2, hleg3, hleg31, hleg449, hleg4657, ite_self]
    ring
  have hd0_ne : ((d0 : ℤ) : ZMod 17) ≠ 0 := by
    intro h0
    have h17d : 17 ∣ d0 := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (d0 : ℤ) 17).mp (by simpa using h0))
    have : 17 ∣ 388924698 := dvd_trans h17d hd0
    norm_num at this
  constructor
  · intro hev
    rw [← show legendreSym 17 (d0 : ℤ) = 1 ↔ IsSquare (d0 : ZMod 17) from by
      simpa using legendreSym.eq_one_iff 17 hd0_ne, hd_leg]
    by_cases h3 : 3 ∣ d0 <;> by_cases h31 : 31 ∣ d0 <;> by_cases h449 : 449 ∣ d0 <;>
      simp only [h3, h31, h449, ↓reduceIte] at hev ⊢
    all_goals first | (norm_num; done) | (exfalso; rcases hev with ⟨k, hk⟩; omega)
  · intro hodd
    rw [← show legendreSym 17 (d0 : ℤ) = 1 ↔ IsSquare (d0 : ZMod 17) from by
      simpa using legendreSym.eq_one_iff 17 hd0_ne, hd_leg]
    by_cases h3 : 3 ∣ d0 <;> by_cases h31 : 31 ∣ d0 <;> by_cases h449 : 449 ∣ d0 <;>
      simp only [h3, h31, h449, ↓reduceIte] at hodd ⊢
    all_goals first | (norm_num; done) | (exfalso; rcases hodd with ⟨k, hk⟩; omega)

private lemma zmod17_not_isSquare_mul_of_not_isSquare {a b : ZMod 17}
    (ha0 : a ≠ 0) (ha : IsSquare a) (hb : ¬ IsSquare b) : ¬ IsSquare (a * b) := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro ⟨z, hz⟩; apply hb
  obtain ⟨u, hu⟩ := ha
  have hu0 : u ≠ 0 := by intro h; apply ha0; rw [hu, h, mul_zero]
  refine ⟨z * u⁻¹, ?_⟩
  calc b = (a * b) * a⁻¹ := by rw [mul_comm a b, mul_assoc, mul_inv_cancel₀ ha0, mul_one]
    _ = (z * z) * (u * u)⁻¹ := by rw [hz, hu]
    _ = (z * u⁻¹) * (z * u⁻¹) := by field_simp [hu0]

private lemma card_range_alphaHom_6611719866_le_64 :
    Nat.card (Set.range (alphaHom (by norm_num : (6611719866 : ℚ) ≠ 0))) ≤ 64 := by
  let hnZ : (6611719866 : ℤ) ≠ 0 := by norm_num
  let hnQ : (6611719866 : ℚ) ≠ 0 := by norm_num
  let S : Finset ℕ := {2, 3, 17, 31, 449, 4657}
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hprod : ∏ p ∈ S, p = 6611719866 := by decide
  have hsf : Squarefree (6611719866 : ℕ) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro t ht ht2
    have htd : t ∣ 2 * 3 * 17 * 31 * 449 * 4657 := by
      rw [show 2 * 3 * 17 * 31 * 449 * 4657 = 6611719866 by norm_num]
      exact dvd_trans (dvd_mul_right t t) ht2
    rcases ht.dvd_mul.mp htd with hpre | h4657
    · rcases ht.dvd_mul.mp hpre with hpre2 | h449
      · rcases ht.dvd_mul.mp hpre2 with hpre3 | h31
        · rcases ht.dvd_mul.mp hpre3 with hpre4 | h17
          · rcases ht.dvd_mul.mp hpre4 with h2 | h3
            · rw [(Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h2] at ht2; norm_num at ht2
            · rw [(Nat.prime_dvd_prime_iff_eq ht (by norm_num)).mp h3] at ht2; norm_num at ht2
          · rw [(Nat.prime_dvd_prime_iff_eq ht (by norm_num)).mp h17] at ht2; norm_num at ht2
        · rw [(Nat.prime_dvd_prime_iff_eq ht (by norm_num)).mp h31] at ht2; norm_num at ht2
      · rw [(Nat.prime_dvd_prime_iff_eq ht (by norm_num)).mp h449] at ht2; norm_num at ht2
    · rw [(Nat.prime_dvd_prime_iff_eq ht (by norm_num)).mp h4657] at ht2; norm_num at ht2
  have hpar17 : ∀ P : (En (6611719866 : ℚ)).toAffine.Point,
      padicParity 17 (alphaHom hnQ P).toMul =
      padicParity 3 (alphaHom hnQ P).toMul *
      padicParity 31 (alphaHom hnQ P).toMul *
      padicParity 449 (alphaHom hnQ P).toMul := by
    intro P
    rcases P with _ | ⟨x, y, hns⟩
    · rw [show (Affine.Point.zero : (En (6611719866 : ℚ)).toAffine.Point) = 0 from rfl, map_zero]
      rw [show (Additive.toMul (0 : Additive SqClass)) = 1 from rfl, map_one, map_one, map_one, map_one]
      decide
    · by_cases hx : x = 0
      · subst hx
        have hax : Units.mk0 (alpha 6611719866 (.some 0 y hns)) (alpha_ne_zero _ _) =
            Units.mk0 (-1 : ℚ) (by norm_num) := by ext; exact alpha_some_zero _ y hns
        rw [show (alphaHom hnQ (.some 0 y hns)).toMul =
          QuotientGroup.mk (Units.mk0 (alpha 6611719866 (.some 0 y hns)) (alpha_ne_zero _ _)) from rfl, hax]
        have h17 := padicParity_int_eq_one_of_not_dvd (by norm_num : Nat.Prime 17) (m := -1) (by norm_num) (by norm_num)
        have h3 := padicParity_int_eq_one_of_not_dvd (by norm_num : Nat.Prime 3) (m := -1) (by norm_num) (by norm_num)
        have h31 := padicParity_int_eq_one_of_not_dvd (by norm_num : Nat.Prime 31) (m := -1) (by norm_num) (by norm_num)
        have h449 := padicParity_int_eq_one_of_not_dvd (by norm_num : Nat.Prime 449) (m := -1) (by norm_num) (by norm_num)
        simp only [Int.cast_neg, Int.cast_one] at h17 h3 h31 h449
        rw [h17, h3, h31, h449]; rfl
      · by_contra hne
        have hsupp : ∀ r : ℕ, r.Prime → r ∉ S → Even (padicValRat r x) := by
          intro r hr hrS
          have hr_ndvd : ¬ (r : ℤ) ∣ 6611719866 := by
            intro hd; apply hrS
            have hdN : r ∣ 2 * 3 * 17 * 31 * 449 * 4657 := by
              rw [show 2 * 3 * 17 * 31 * 449 * 4657 = 6611719866 by norm_num]
              exact Int.natCast_dvd.mp hd
            rcases hr.dvd_mul.mp hdN with hpre | h4657
            · rcases hr.dvd_mul.mp hpre with hpre2 | h449
              · rcases hr.dvd_mul.mp hpre2 with hpre3 | h31
                · rcases hr.dvd_mul.mp hpre3 with hpre4 | h17
                  · rcases hr.dvd_mul.mp hpre4 with h2 | h3
                    · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2]; simp [S]
                    · rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h3]; simp [S]
                  · rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h17]; simp [S]
                · rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h31]; simp [S]
              · rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h449]; simp [S]
            · rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h4657]; simp [S]
          exact even_padicValRat_of_En_not_dvd hnZ hr hr_ndvd hx
            ((En_equation_iff 6611719866 x y).mp hns.1)
        obtain ⟨s, d, c, hs, hd_pos, hd_dvd, hdc, hd_iff, W, U, V, hcop, heq⟩ :=
          primary_signed_sqClass_int_equation hS (by rw [hprod]; exact hsf)
            (by rw [hprod]; exact ⟨6611719866, by norm_num⟩)
            hx ((En_equation_iff 6611719866 x y).mp hns.1) hsupp
        rw [hprod] at hd_dvd
        have hax : Units.mk0 (alpha 6611719866 (.some x y hns)) (alpha_ne_zero _ _) =
            Units.mk0 x hx := by ext; exact alpha_some_ne_zero hx hns
        have hp17 : Nat.Prime 17 := by norm_num
        have hp3 : Nat.Prime 3 := by norm_num
        have hp31 : Nat.Prime 31 := by norm_num
        have hp449 : Nat.Prime 449 := by norm_num
        have hpar_eq : ∀ q : ℕ, q.Prime →
            (padicParity q (QuotientGroup.mk (Units.mk0 x hx)) = 1 ↔ ¬ q ∣ d) := by
          intro q hq
          rw [padicParity_mk_eq_one_iff hq, Units.val_mk0, hd_iff q hq, not_not]
        have hparity_mismatch :
            ¬ (17 ∣ d ↔ Odd ((if 3 ∣ d then 1 else 0) + (if 31 ∣ d then 1 else 0) + (if 449 ∣ d then 1 else 0))) := by
          intro hiff
          apply hne
          rw [show (alphaHom hnQ (.some x y hns)).toMul =
            QuotientGroup.mk (Units.mk0 (alpha 6611719866 (.some x y hns)) (alpha_ne_zero _ _)) from rfl, hax]
          have h17' := hpar_eq 17 hp17
          have h3' := hpar_eq 3 hp3
          have h31' := hpar_eq 31 hp31
          have h449' := hpar_eq 449 hp449
          have hofAdd_ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
            intro h; exact one_ne_zero (congrArg Multiplicative.toAdd h)
          have hofAdd_sq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
            rw [← ofAdd_add]; congr 1
          by_cases h17d : 17 ∣ d <;> by_cases h3d : 3 ∣ d <;> by_cases h31d : 31 ∣ d <;> by_cases h449d : 449 ∣ d
          all_goals
            simp only [h17d, h3d, h31d, h449d, ↓reduceIte] at hiff h17' h3' h31' h449'
          all_goals
            first
            | (exfalso; revert hiff; decide)
            | (rcases mul_zmod2_cases (padicParity 17 (QuotientGroup.mk (Units.mk0 x hx))) with h17e | h17e <;>
               rcases mul_zmod2_cases (padicParity 3 (QuotientGroup.mk (Units.mk0 x hx))) with h3e | h3e <;>
               rcases mul_zmod2_cases (padicParity 31 (QuotientGroup.mk (Units.mk0 x hx))) with h31e | h31e <;>
               rcases mul_zmod2_cases (padicParity 449 (QuotientGroup.mk (Units.mk0 x hx))) with h449e | h449e <;>
               simp only [h17e, h3e, h31e, h449e, mul_one, one_mul, hofAdd_sq, hofAdd_ne,
                 not_true_eq_false, not_false_eq_true, iff_true, iff_false] at h17' h3' h31' h449' ⊢ <;>
               try simp_all)
        by_cases h17d : 17 ∣ d
        · obtain ⟨d0, rfl⟩ := h17d
          have hd0_dvd : d0 ∣ 388924698 := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 17)).mp
            (by simpa [show 17 * 388924698 = 6611719866 by norm_num] using hd_dvd)
          have h17_ndvd_d0 : ¬ 17 ∣ d0 := fun h => by
            have : 17 ∣ 388924698 := dvd_trans h hd0_dvd
            norm_num at this
          have h3_iff : 3 ∣ 17 * d0 ↔ 3 ∣ d0 := (hp3.coprime_iff_not_dvd.mpr (by norm_num)).dvd_mul_left
          have h31_iff : 31 ∣ 17 * d0 ↔ 31 ∣ d0 := (hp31.coprime_iff_not_dvd.mpr (by norm_num)).dvd_mul_left
          have h449_iff : 449 ∣ 17 * d0 ↔ 449 ∣ d0 := (hp449.coprime_iff_not_dvd.mpr (by norm_num)).dvd_mul_left
          have hev_d0 : Even ((if 3 ∣ d0 then 1 else 0) + (if 31 ∣ d0 then 1 else 0) + (if 449 ∣ d0 then 1 else 0)) := by
            by_contra hodd
            rw [Nat.not_even_iff_odd] at hodd
            apply hparity_mismatch
            simp only [h3_iff, h31_iff, h449_iff]
            exact ⟨fun _ => hodd, fun _ => dvd_mul_right 17 d0⟩
          have hd0_sq : IsSquare (d0 : ZMod 17) := (zmod17_legendre_of_dvd_388924698 hd0_dvd).1 hev_d0
          have hc_eq : (17 : ℤ) ∣ c := by
            have : (17 : ℤ) ∣ (6611719866 : ℤ) ^ 2 := ⟨17 * 388924698 ^ 2, by norm_num⟩
            -- d * c = 6611719866^2 = 17^2 * 388924698^2, d = 17 * d0 => 17 ∣ c
            have hmul : (17 : ℤ) * ((d0 : ℤ) * (c : ℤ)) = 17 * (17 * 388924698 ^ 2) := by
              calc (17 : ℤ) * ((d0 : ℤ) * (c : ℤ)) = ((17 * d0 : ℕ) : ℤ) * (c : ℤ) := by push_cast; ring
                _ = (6611719866 : ℤ) ^ 2 := hdc
                _ = 17 * (17 * 388924698 ^ 2) := by norm_num
            have hdc0 : (d0 : ℤ) * (c : ℤ) = 17 * 388924698 ^ 2 :=
              mul_left_cancel₀ (by norm_num) hmul
            have hd0_cop : IsCoprime (17 : ℤ) (d0 : ℤ) :=
              (Int.isCoprime_iff_nat_coprime).mpr (by simpa using hp17.coprime_iff_not_dvd.mpr h17_ndvd_d0)
            exact hd0_cop.dvd_of_dvd_mul_left ⟨388924698 ^ 2, hdc0⟩
          obtain ⟨c0, hc0⟩ := hc_eq
          have hdc0 : (d0 : ℤ) * c0 = 388924698 ^ 2 := by
            apply mul_left_cancel₀ (by norm_num : (17 * 17 : ℤ) ≠ 0)
            calc (17 * 17 : ℤ) * ((d0 : ℤ) * c0) = ((17 * d0 : ℕ) : ℤ) * (17 * c0) := by push_cast; ring
              _ = ((17 * d0 : ℕ) : ℤ) * (c : ℤ) := by rw [← hc0]
              _ = 6611719866 ^ 2 := hdc
              _ = (17 * 17 : ℤ) * 388924698 ^ 2 := by norm_num
          have h17W : (17 : ℤ) ∣ W ^ 2 := by
            refine ⟨s * (d0 : ℤ) * U ^ 4 - s * c0 * V ^ 4, ?_⟩
            rw [hc0] at heq; push_cast at heq; linear_combination heq
          obtain ⟨W₁, rfl⟩ := (Nat.prime_iff_prime_int.mp hp17).dvd_of_dvd_pow h17W
          have heq1 : 17 * W₁ ^ 2 = s * (d0 : ℤ) * U ^ 4 - s * c0 * V ^ 4 := by
            apply mul_left_cancel₀ (by norm_num : (17 : ℤ) ≠ 0)
            rw [hc0] at heq; push_cast at heq; linear_combination heq
          have hz := congrArg (Int.cast : ℤ → ZMod 17) heq1
          push_cast at hz
          rw [show (17 : ZMod 17) = 0 from rfl, zero_mul] at hz
          have : Fact (Nat.Prime 17) := ⟨hp17⟩
          have hs_ne0 : (s : ZMod 17) ≠ 0 := by rcases hs with rfl | rfl <;> decide +revert
          have h1 : (d0 : ZMod 17) * (U : ZMod 17) ^ 4 = (c0 : ZMod 17) * (V : ZMod 17) ^ 4 := by
            have h0 : (s : ZMod 17) * ((d0 : ZMod 17) * (U : ZMod 17) ^ 4 - (c0 : ZMod 17) * (V : ZMod 17) ^ 4) = 0 := by
              linear_combination -hz
            linear_combination (mul_eq_zero.mp h0).resolve_left hs_ne0
          have hc_mod : (d0 : ZMod 17) * (c0 : ZMod 17) = (388924698 : ZMod 17) ^ 2 := by
            calc (d0 : ZMod 17) * (c0 : ZMod 17) = ((d0 : ℤ) * c0 : ℤ) := by push_cast; ring
              _ = ((388924698 ^ 2 : ℤ) : ZMod 17) := by rw [hdc0]
              _ = (388924698 : ZMod 17) ^ 2 := by push_cast; ring
          have hmul : (d0 : ZMod 17) ^ 2 * (U : ZMod 17) ^ 4 = (388924698 : ZMod 17) ^ 2 * (V : ZMod 17) ^ 4 := by
            calc (d0 : ZMod 17) ^ 2 * (U : ZMod 17) ^ 4
                = (d0 : ZMod 17) * ((d0 : ZMod 17) * (U : ZMod 17) ^ 4) := by ring
              _ = (d0 : ZMod 17) * ((c0 : ZMod 17) * (V : ZMod 17) ^ 4) := by rw [h1]
              _ = ((d0 : ZMod 17) * (c0 : ZMod 17)) * (V : ZMod 17) ^ 4 := by ring
              _ = (388924698 : ZMod 17) ^ 2 * (V : ZMod 17) ^ 4 := by rw [hc_mod]
          have hd0_ne : (d0 : ZMod 17) ≠ 0 := by
            intro h0
            exact h17_ndvd_d0 (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (d0 : ℤ) 17).mp (by simpa using h0)))
          have hUV := zmod17_sq_mul_fourth_eq_false hd0_sq hd0_ne hmul
          have h17U : (17 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 17).mp hUV.1
          have h17V : (17 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 17).mp hUV.2
          have hunit : IsUnit (17 : ℤ) := hcop.isUnit_of_dvd' h17U h17V
          rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h
        · have hd_dvd0 : d ∣ 388924698 :=
            (hp17.coprime_iff_not_dvd.mpr h17d).symm.dvd_of_dvd_mul_right
              (by simpa [show 388924698 * 17 = 6611719866 by norm_num] using hd_dvd)
          have hodd_d : Odd ((if 3 ∣ d then 1 else 0) + (if 31 ∣ d then 1 else 0) + (if 449 ∣ d then 1 else 0)) := by
            by_contra hev
            exact hparity_mismatch ⟨fun h => False.elim (h17d h), fun h => False.elim (hev h)⟩
          have hd_nsq : ¬ IsSquare (d : ZMod 17) := (zmod17_legendre_of_dvd_388924698 hd_dvd0).2 hodd_d
          have hsq_neg1 : IsSquare (-1 : ZMod 17) := ⟨4, rfl⟩
          have hnot_sq_sd : ¬ IsSquare ((s : ZMod 17) * (d : ZMod 17)) := by
            rcases hs with rfl | rfl
            · simpa using hd_nsq
            · exact zmod17_not_isSquare_mul_of_not_isSquare (by decide +revert : (-1 : ZMod 17) ≠ 0) hsq_neg1 hd_nsq
          have h289_c : (289 : ℤ) ∣ c := by
            have hd_cop : IsCoprime (289 : ℤ) (d : ℤ) :=
              (Int.isCoprime_iff_nat_coprime).mpr (by
                simpa using (hp17.coprime_iff_not_dvd.mpr h17d).pow_left (n := 2))
            exact hd_cop.dvd_of_dvd_mul_left ⟨388924698 ^ 2, by rw [hdc]; norm_num⟩
          obtain ⟨c0, hc0⟩ := h289_c
          have hdc0 : (d : ℤ) * c0 = 388924698 ^ 2 := by
            apply mul_left_cancel₀ (by norm_num : (289 : ℤ) ≠ 0)
            calc (289 : ℤ) * ((d : ℤ) * c0) = (d : ℤ) * (289 * c0) := by ring
              _ = (d : ℤ) * (c : ℤ) := by rw [← hc0]
              _ = 6611719866 ^ 2 := hdc
              _ = 289 * 388924698 ^ 2 := by norm_num
          have heq' : W ^ 2 = s * (d : ℤ) * U ^ 4 - s * (289 * c0) * V ^ 4 := by
            rw [← hc0]; exact heq
          have hz1 := congrArg (Int.cast : ℤ → ZMod 17) heq'
          push_cast at hz1
          rw [show (289 : ZMod 17) = 0 from rfl] at hz1
          simp only [zero_mul, mul_zero, sub_zero] at hz1
          have : Fact (Nat.Prime 17) := ⟨hp17⟩
          have hsol1 := zmod_sq_eq_zero_of_non_square hnot_sq_sd (W : ZMod 17) ((U : ZMod 17) ^ 2)
            (by linear_combination hz1)
          have hU0 : (U : ZMod 17) = 0 :=
            mul_self_eq_zero.mp (by linear_combination hsol1.2 : (U : ZMod 17) * (U : ZMod 17) = 0)
          have h17U : (17 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 17).mp hU0
          have h17W : (17 : ℤ) ∣ W := (ZMod.intCast_zmod_eq_zero_iff_dvd W 17).mp hsol1.1
          obtain ⟨U₁, rfl⟩ := id h17U
          obtain ⟨W₁, rfl⟩ := id h17W
          have heq2 : W₁ ^ 2 = s * (d : ℤ) * 289 * U₁ ^ 4 - s * c0 * V ^ 4 := by
            apply mul_left_cancel₀ (by norm_num : (289 : ℤ) ≠ 0)
            rw [hc0] at heq; linear_combination heq
          have hz2 := congrArg (Int.cast : ℤ → ZMod 17) heq2
          push_cast at hz2
          rw [show (289 : ZMod 17) = 0 from rfl, mul_zero, zero_mul, zero_sub] at hz2
          have hnot_sq_neg_sc0 : ¬ IsSquare ((-1 : ZMod 17) * ((s : ZMod 17) * (c0 : ZMod 17))) := by
            intro ⟨z, hz⟩
            apply hnot_sq_sd
            have hc0_mod : (d : ZMod 17) * (c0 : ZMod 17) = (388924698 : ZMod 17) ^ 2 := by
              calc (d : ZMod 17) * (c0 : ZMod 17) = ((d : ℤ) * c0 : ℤ) := by push_cast; ring
                _ = ((388924698 ^ 2 : ℤ) : ZMod 17) := by rw [hdc0]
                _ = (388924698 : ZMod 17) ^ 2 := by push_cast; ring
            have hz0 : z ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hz
              have hc0_0 : (c0 : ZMod 17) = 0 := by
                have hhs : ((s : ZMod 17) * (c0 : ZMod 17)) = 0 := by linear_combination -hz
                exact (mul_eq_zero.mp hhs).resolve_left (by rcases hs with rfl | rfl <;> norm_num)
              rw [hc0_0, mul_zero] at hc0_mod
              exact absurd hc0_mod.symm (by
                intro h
                have h17 : (17 : ℤ) ∣ (388924698 : ℤ) ^ 2 :=
                  (ZMod.intCast_zmod_eq_zero_iff_dvd (388924698 ^ 2) 17).mp (by rw [← h]; push_cast; ring)
                norm_num at h17)
            have hs2 : (s : ZMod 17) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
            obtain ⟨k, hk⟩ := hsq_neg1
            refine ⟨(s : ZMod 17) * k * (388924698 : ZMod 17) * z⁻¹, ?_⟩
            calc (s : ZMod 17) * (d : ZMod 17)
                = ((s : ZMod 17) * (d : ZMod 17)) * ((z * z) * (z * z)⁻¹) := by
                  rw [mul_inv_cancel₀ (mul_ne_zero hz0 hz0), mul_one]
              _ = ((s : ZMod 17) ^ 2 * (-1 : ZMod 17) * ((d : ZMod 17) * (c0 : ZMod 17))) * (z * z)⁻¹ := by
                  rw [← hz]; ring
              _ = (1 * (k * k) * (388924698 : ZMod 17) ^ 2) * (z * z)⁻¹ := by
                  rw [hs2, ← hk, hc0_mod]
              _ = ((s : ZMod 17) * k * (388924698 : ZMod 17) * z⁻¹) *
                    ((s : ZMod 17) * k * (388924698 : ZMod 17) * z⁻¹) := by
                  calc (1 * (k * k) * (388924698 : ZMod 17) ^ 2) * (z * z)⁻¹
                      = ((s : ZMod 17) ^ 2 * (k * k) * (388924698 : ZMod 17) ^ 2) * (z * z)⁻¹ := by rw [hs2]
                    _ = ((s : ZMod 17) * k * (388924698 : ZMod 17) * z⁻¹) *
                        ((s : ZMod 17) * k * (388924698 : ZMod 17) * z⁻¹) := by
                      rw [mul_inv]; ring
          have hsol2 := zmod_sq_eq_zero_of_non_square hnot_sq_neg_sc0 (W₁ : ZMod 17) ((V : ZMod 17) ^ 2)
            (by linear_combination hz2)
          have hV0 : (V : ZMod 17) = 0 :=
            mul_self_eq_zero.mp (by linear_combination hsol2.2 : (V : ZMod 17) * (V : ZMod 17) = 0)
          have h17V : (17 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 17).mp hV0
          have hunit : IsUnit (17 : ℤ) := hcop.isUnit_of_dvd' ⟨U₁, by ring⟩ h17V
          rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h
  let u : Set.range (alphaHom hnQ) → ℚˣ :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose
  have hu : ∀ y, QuotientGroup.mk (u y) = y.1.toMul :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose_spec
  let f : Set.range (alphaHom hnQ) → Bool × Bool × Bool × Bool × Bool × Bool :=
    fun y => (decide (0 < (u y : ℚ)),
              decide (padicParity 2 (QuotientGroup.mk (u y)) = 1),
              decide (padicParity 3 (QuotientGroup.mk (u y)) = 1),
              decide (padicParity 31 (QuotientGroup.mk (u y)) = 1),
              decide (padicParity 449 (QuotientGroup.mk (u y)) = 1),
              decide (padicParity 4657 (QuotientGroup.mk (u y)) = 1))
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    have hsgn : decide (0 < (u y₁ : ℚ)) = decide (0 < (u y₂ : ℚ)) := congrArg Prod.fst h
    have h2' : decide (padicParity 2 (QuotientGroup.mk (u y₁)) = 1) =
        decide (padicParity 2 (QuotientGroup.mk (u y₂)) = 1) := congrArg (fun x => x.2.1) h
    have h3' : decide (padicParity 3 (QuotientGroup.mk (u y₁)) = 1) =
        decide (padicParity 3 (QuotientGroup.mk (u y₂)) = 1) := congrArg (fun x => x.2.2.1) h
    have h31' : decide (padicParity 31 (QuotientGroup.mk (u y₁)) = 1) =
        decide (padicParity 31 (QuotientGroup.mk (u y₂)) = 1) := congrArg (fun x => x.2.2.2.1) h
    have h449' : decide (padicParity 449 (QuotientGroup.mk (u y₁)) = 1) =
        decide (padicParity 449 (QuotientGroup.mk (u y₂)) = 1) := congrArg (fun x => x.2.2.2.2.1) h
    have h4657' : decide (padicParity 4657 (QuotientGroup.mk (u y₁)) = 1) =
        decide (padicParity 4657 (QuotientGroup.mk (u y₂)) = 1) := congrArg (fun x => x.2.2.2.2.2) h
    have hpar2 := mul_zmod2_eq_of_decide_eq _ _ h2'
    have hpar3 := mul_zmod2_eq_of_decide_eq _ _ h3'
    have hpar31 := mul_zmod2_eq_of_decide_eq _ _ h31'
    have hpar449 := mul_zmod2_eq_of_decide_eq _ _ h449'
    have hpar4657 := mul_zmod2_eq_of_decide_eq _ _ h4657'
    have hpar17 : padicParity 17 (QuotientGroup.mk (u y₁)) =
        padicParity 17 (QuotientGroup.mk (u y₂)) := by
      have h17_y : ∀ y : Set.range (alphaHom hnQ),
          padicParity 17 (QuotientGroup.mk (u y)) =
          padicParity 3 (QuotientGroup.mk (u y)) *
          padicParity 31 (QuotientGroup.mk (u y)) *
          padicParity 449 (QuotientGroup.mk (u y)) := by
        intro y
        obtain ⟨P, hP⟩ := y.2
        have := hpar17 P
        rw [hP, ← hu y] at this
        exact this
      rw [h17_y y₁, h17_y y₂, hpar3, hpar31, hpar449]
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
      by_cases hr2 : r = 2
      · subst hr2; rw [hpar2, inv_mul_cancel]
      · by_cases hr3 : r = 3
        · subst hr3; rw [hpar3, inv_mul_cancel]
        · by_cases hr17 : r = 17
          · subst hr17; rw [hpar17, inv_mul_cancel]
          · by_cases hr31 : r = 31
            · subst hr31; rw [hpar31, inv_mul_cancel]
            · by_cases hr449 : r = 449
              · subst hr449; rw [hpar449, inv_mul_cancel]
              · by_cases hr4657 : r = 4657
                · subst hr4657; rw [hpar4657, inv_mul_cancel]
                · obtain ⟨P₁, hP₁⟩ := y₁.2
                  obtain ⟨P₂, hP₂⟩ := y₂.2
                  have hr_ndvd : ¬ (r : ℤ) ∣ 6611719866 := by
                    intro hd
                    have hdN : r ∣ 2 * 3 * 17 * 31 * 449 * 4657 := by
                      rw [show 2 * 3 * 17 * 31 * 449 * 4657 = 6611719866 by norm_num]
                      exact Int.natCast_dvd.mp hd
                    rcases hr.dvd_mul.mp hdN with hpre | h4657
                    · rcases hr.dvd_mul.mp hpre with hpre2 | h449
                      · rcases hr.dvd_mul.mp hpre2 with hpre3 | h31
                        · rcases hr.dvd_mul.mp hpre3 with hpre4 | h17
                          · rcases hr.dvd_mul.mp hpre4 with h2 | h3
                            · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
                            · exact hr3 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h3)
                          · exact hr17 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h17)
                        · exact hr31 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h31)
                      · exact hr449 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h449)
                    · exact hr4657 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h4657)
                  have hpar_P : ∀ P : (En (6611719866 : ℚ)).toAffine.Point,
                      padicParity r (alphaHom hnQ P).toMul = 1 := by
                    intro P
                    change padicParity r (QuotientGroup.mk _) = 1
                    rw [padicParity_mk_eq_one_iff hr, Units.val_mk0]
                    rcases P with _ | ⟨x, y, hns⟩
                    · rw [show (Affine.Point.zero : (En (6611719866 : ℚ)).toAffine.Point) = 0 from rfl,
                          alpha_zero]; simp
                    · by_cases hx : x = 0
                      · subst hx; rw [alpha_some_zero]; simp
                      · rw [alpha_some_ne_zero hx hns]
                        exact even_padicValRat_of_En_not_dvd hnZ hr hr_ndvd hx
                          ((En_equation_iff 6611719866 x y).mp hns.1)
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
      ≤ Nat.card (Bool × Bool × Bool × Bool × Bool × Bool) := Nat.card_le_card_of_injective f hf
    _ = 64 := by norm_num [Nat.card_prod]

/-! ### 3. Dual Upper Bound: `Nat.card (Set.range (alphaDualHom hnQ)) ≤ 4` -/

private lemma int_sq_mod3_ne_two (a : ℤ) : a ^ 2 % 3 ≠ 2 := by
  have hm : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hm with h | h | h <;>
  · have hq : a = 3 * (a / 3) + a % 3 := by omega
    rw [hq, h]; ring_nf; omega

private lemma int_mod3_eq_zero_of_sq_eq_two_mul_fourth {w u d : ℤ}
    (hd : d % 3 = 2) (h : w ^ 2 % 3 = (d * u ^ 4) % 3) : (3 : ℤ) ∣ w ∧ (3 : ℤ) ∣ u := by
  have hdq : d = 3 * (d / 3) + 2 := by omega
  have hw : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
  have hu : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  have h1 : w % 3 = 0 ∧ u % 3 = 0 := by
    rcases hw with hw | hw | hw <;> rcases hu with hu | hu | hu
    · exact ⟨hw, hu⟩
    all_goals
      have hwq : w = 3 * (w / 3) + w % 3 := by omega
      have huq : u = 3 * (u / 3) + u % 3 := by omega
      rw [hwq, huq, hdq, hw, hu] at h
      ring_nf at h
      omega
  exact ⟨Int.dvd_of_emod_eq_zero h1.1, Int.dvd_of_emod_eq_zero h1.2⟩

private lemma no_primitive_sol_dual_6611719866_mod3
    {d c : ℕ} (hd_dvd : d ∣ 17 * 449 * 4657)
    (hdc : (d : ℤ) * (c : ℤ) = 4 * (6611719866 : ℤ) ^ 2)
    (hd_mod3 : d % 3 = 2)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = (d : ℤ) * U ^ 4 + (c : ℤ) * V ^ 4) : False := by
  have h9_c : (9 : ℤ) ∣ (c : ℤ) := by
    have hd_ndvd3 : ¬ 3 ∣ d := by omega
    have h3_cop : IsCoprime (9 : ℤ) (d : ℤ) :=
      (Int.isCoprime_iff_nat_coprime).mpr (by
        simpa using ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr hd_ndvd3).pow_left (n := 2))
    exact h3_cop.dvd_of_dvd_mul_left ⟨4 * 2203906622 ^ 2, by rw [hdc]; norm_num⟩
  obtain ⟨c0, hc0⟩ := h9_c
  have hdc0 : (d : ℤ) * c0 = 4 * 2203906622 ^ 2 := by
    apply mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0)
    calc (9 : ℤ) * ((d : ℤ) * c0) = (d : ℤ) * (9 * c0) := by ring
      _ = (d : ℤ) * (c : ℤ) := by rw [← hc0]
      _ = 4 * 6611719866 ^ 2 := hdc
      _ = 9 * (4 * 2203906622 ^ 2) := by norm_num
  have hmod1 : W ^ 2 % 3 = ((d : ℤ) * U ^ 4) % 3 := by
    have heq' : W ^ 2 = (d : ℤ) * U ^ 4 + 3 * (3 * c0 * V ^ 4) := by rw [hc0] at heq; linear_combination heq
    rw [heq']; omega
  obtain ⟨h3W, h3U⟩ := int_mod3_eq_zero_of_sq_eq_two_mul_fourth (by exact_mod_cast hd_mod3) hmod1
  obtain ⟨U₁, rfl⟩ := id h3U
  obtain ⟨W₁, rfl⟩ := id h3W
  have heq2 : W₁ ^ 2 = 9 * (d : ℤ) * U₁ ^ 4 + c0 * V ^ 4 := by
    apply mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0)
    rw [hc0] at heq; linear_combination heq
  have hc0_mod3 : c0 % 3 = 2 := by
    have hprod_mod : ((d : ℤ) * c0) % 3 = 1 := by rw [hdc0]; norm_num
    have hdq : (d : ℤ) = 3 * ((d : ℤ) / 3) + 2 := by omega
    have hcm : c0 % 3 = 0 ∨ c0 % 3 = 1 ∨ c0 % 3 = 2 := by omega
    rcases hcm with h | h | h
    · exfalso; have hcq : c0 = 3 * (c0 / 3) + c0 % 3 := by omega
      rw [hdq, hcq, h] at hprod_mod; ring_nf at hprod_mod; omega
    · exfalso; have hcq : c0 = 3 * (c0 / 3) + c0 % 3 := by omega
      rw [hdq, hcq, h] at hprod_mod; ring_nf at hprod_mod; omega
    · exact h
  have hmod2 : W₁ ^ 2 % 3 = (c0 * V ^ 4) % 3 := by
    have heq2' : W₁ ^ 2 = c0 * V ^ 4 + 3 * (3 * (d : ℤ) * U₁ ^ 4) := by linear_combination heq2
    rw [heq2']; omega
  obtain ⟨_, h3V⟩ := int_mod3_eq_zero_of_sq_eq_two_mul_fourth hc0_mod3 hmod2
  have hunit : IsUnit (3 : ℤ) := hcop.isUnit_of_dvd' ⟨U₁, by ring⟩ h3V
  rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h

private lemma card_range_alphaDualHom_6611719866_le_4 :
    Nat.card (Set.range (alphaDualHom (by norm_num : (6611719866 : ℚ) ≠ 0))) ≤ 4 := by
  let hnZ : (6611719866 : ℤ) ≠ 0 := by norm_num
  let hnQ : (6611719866 : ℚ) ≠ 0 := by norm_num
  let S : Finset ℕ := {2, 3, 17, 31, 449, 4657}
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp31 : Nat.Prime 31 := by norm_num
  have hp449 : Nat.Prime 449 := by norm_num
  have hp4657 : Nat.Prime 4657 := by norm_num
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hprod : ∏ p ∈ S, p = 6611719866 := by decide
  have hno_sq : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ 6611719866 := by
    intro q hq hq2
    have hqd : q ∣ 2 * 3 * 17 * 31 * 449 * 4657 := by
      rw [show 2 * 3 * 17 * 31 * 449 * 4657 = 6611719866 by norm_num]
      exact dvd_trans (dvd_pow_self q two_ne_zero) hq2
    rcases hq.dvd_mul.mp hqd with hpre | h4657
    · rcases hq.dvd_mul.mp hpre with hpre2 | h449
      · rcases hq.dvd_mul.mp hpre2 with hpre3 | h31
        · rcases hq.dvd_mul.mp hpre3 with hpre4 | h17
          · rcases hq.dvd_mul.mp hpre4 with h2 | h3
            · rw [(Nat.prime_dvd_prime_iff_eq hq hp2).mp h2] at hq2; norm_num at hq2
            · rw [(Nat.prime_dvd_prime_iff_eq hq hp3).mp h3] at hq2; norm_num at hq2
          · rw [(Nat.prime_dvd_prime_iff_eq hq hp17).mp h17] at hq2; norm_num at hq2
        · rw [(Nat.prime_dvd_prime_iff_eq hq hp31).mp h31] at hq2; norm_num at hq2
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp449).mp h449] at hq2; norm_num at hq2
    · rw [(Nat.prime_dvd_prime_iff_eq hq hp4657).mp h4657] at hq2; norm_num at hq2
  have hsupp : ∀ Q' : (EnDual (6611719866 : ℚ)).toAffine.Point, ∀ r : ℕ, r.Prime → r ∉ S →
      Even (padicValRat r (alphaDual 6611719866 Q')) := by
    intro Q' r hr hrS
    have hmem := alphaDualHom_mem_Q_S_2 (n := 6611719866) (by norm_num) Q'
    have hr_sup : r ∉ supportPrimes 6611719866 := by
      intro hs; apply hrS
      rw [supportPrimes, Nat.mem_primeFactors] at hs
      have hdvd : r ∣ 2 * (2 * 3 * 17 * 31 * 449 * 4657) := by
        simpa [show Int.natAbs (2 * 6611719866) = 2 * (2 * 3 * 17 * 31 * 449 * 4657) by norm_num] using hs.2.1
      rcases hr.dvd_mul.mp hdvd with h2' | hdvd'
      · rw [(Nat.prime_dvd_prime_iff_eq hr hp2).mp h2']; simp [S]
      · rcases hr.dvd_mul.mp hdvd' with hpre | h4657
        · rcases hr.dvd_mul.mp hpre with hpre2 | h449
          · rcases hr.dvd_mul.mp hpre2 with hpre3 | h31
            · rcases hr.dvd_mul.mp hpre3 with hpre4 | h17
              · rcases hr.dvd_mul.mp hpre4 with h2 | h3
                · rw [(Nat.prime_dvd_prime_iff_eq hr hp2).mp h2]; simp [S]
                · rw [(Nat.prime_dvd_prime_iff_eq hr hp3).mp h3]; simp [S]
              · rw [(Nat.prime_dvd_prime_iff_eq hr hp17).mp h17]; simp [S]
            · rw [(Nat.prime_dvd_prime_iff_eq hr hp31).mp h31]; simp [S]
          · rw [(Nat.prime_dvd_prime_iff_eq hr hp449).mp h449]; simp [S]
        · rw [(Nat.prime_dvd_prime_iff_eq hr hp4657).mp h4657]; simp [S]
    have hpar := hmem r hr hr_sup
    change padicParity r (QuotientGroup.mk _) = 1 at hpar
    rwa [padicParity_mk_eq_one_iff hr, Units.val_mk0] at hpar
  have hQ_rules : ∀ Q : (EnDual (6611719866 : ℚ)).toAffine.Point,
      padicParity 2 (alphaDualHom hnQ Q).toMul = 1 ∧
      padicParity 3 (alphaDualHom hnQ Q).toMul = 1 ∧
      padicParity 31 (alphaDualHom hnQ Q).toMul = 1 ∧
      padicParity 17 (alphaDualHom hnQ Q).toMul = padicParity 449 (alphaDualHom hnQ Q).toMul := by
    intro Q
    obtain ⟨r, hr0, ha_eq⟩ := dual_sqClass_oddSupport_equation (n := 6611719866) (by norm_num) S hS hsupp Q
    let d : ℕ := oddSupportProd S (alphaDual 6611719866 Q)
    have hd_pos : 0 < d := oddSupportProd_pos hS _
    have hd_dvd : d ∣ 6611719866 := by
      have h1 := oddSupportProd_dvd_prod S (alphaDual 6611719866 Q)
      rwa [hprod] at h1
    have hpar_eq : ∀ q : ℕ, q.Prime → ¬ q ∣ d →
        padicParity q (alphaDualHom hnQ Q).toMul = 1 := by
      intro q hq hq_ndvd
      change padicParity q (QuotientGroup.mk _) = 1
      rw [padicParity_mk_eq_one_iff hq, Units.val_mk0]
      have : Fact q.Prime := ⟨hq⟩
      have h_eq' : alphaDual 6611719866 Q = (d : ℚ) * r ^ 2 := ha_eq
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
      have h_eq' : alphaDual 6611719866 Q = (q : ℚ) * ((m : ℚ) * r ^ 2) := by
        calc alphaDual 6611719866 Q = (d : ℚ) * r ^ 2 := ha_eq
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
    · rw [show (Affine.Point.zero : (EnDual (6611719866 : ℚ)).toAffine.Point) = 0 from rfl, map_zero]
      rw [show (Additive.toMul (0 : Additive SqClass)) = 1 from rfl]
      simp only [map_one, and_self]
    · by_cases hX : X = 0
      · subst hX
        have haX : Units.mk0 (alphaDual 6611719866 (.some 0 Y hns)) (alphaDual_ne_zero _ _) =
            Units.mk0 (1 : ℚ) (by norm_num) := by ext; exact alphaDual_some_zero (6611719866 : ℚ) Y hns
        rw [show (alphaDualHom hnQ (.some 0 Y hns)).toMul =
          QuotientGroup.mk (Units.mk0 (alphaDual 6611719866 (.some 0 Y hns)) (alphaDual_ne_zero _ _)) from rfl,
          haX, show (Units.mk0 (1 : ℚ) (by norm_num) : ℚˣ) = 1 from Units.ext rfl, QuotientGroup.mk_one]
        simp only [map_one, and_self]
      · have ha_eq' : X = (d : ℚ) * r ^ 2 := by
          simpa only [d, alphaDual_some_ne_zero hX] using ha_eq
        have hcurve := (EnDual_equation_iff 6611719866 X Y).mp hns.1
        obtain ⟨cN, hcN⟩ := dvd_trans hd_dvd (show 6611719866 ∣ 4 * 6611719866 ^ 2 by norm_num)
        have hdc : (d : ℤ) * (cN : ℤ) = 4 * (6611719866 : ℤ) ^ 2 := by exact_mod_cast hcN.symm
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := 6611719866) (d := d) (c := cN)
            (by exact_mod_cast hd_pos.ne') hdc
            (oddSupportProd_int_dvd_of_dvd_sq S hS _)
            hX hcurve hr0 ha_eq'
        have hno2 : ¬ 2 ∣ d := by
          intro h2d
          obtain ⟨d₀, hd₀⟩ := h2d
          have hd0_odd : d₀ % 2 = 1 := by
            by_contra hev
            have h2d0 : 2 ∣ d₀ := by omega
            have h4 : 4 ∣ 6611719866 := dvd_trans (by rw [hd₀]; exact mul_dvd_mul_left 2 h2d0) hd_dvd
            norm_num at h4
          have hd_mod4 : (d : ℤ) % 4 = 2 := by rw [hd₀]; omega
          have hc_mod16 : (cN : ℤ) % 16 = 8 := by
            obtain ⟨k, hk⟩ := hd_dvd
            have hc_eq : cN = 4 * k * 6611719866 := by
              have hdcN : d * cN = 4 * 6611719866 ^ 2 := hcN.symm
              apply mul_left_cancel₀ hd_pos.ne'
              calc d * cN = 4 * 6611719866 ^ 2 := hdcN
                _ = 4 * (d * k) * 6611719866 := by rw [← hk]; ring
                _ = d * (4 * k * 6611719866) := by ring
            have hk_odd : k % 2 = 1 := by
              by_contra hev
              have h2k : 2 ∣ k := by omega
              obtain ⟨k₀, hk₀⟩ := h2k
              have h4 : 4 ∣ 6611719866 := by
                refine ⟨d₀ * k₀, ?_⟩
                calc 6611719866 = d * k := hk
                  _ = (2 * d₀) * (2 * k₀) := by rw [hd₀, hk₀]
                  _ = 4 * (d₀ * k₀) := by ring
              norm_num at h4
            rw [hc_eq]
            have hk1 : k = 2 * (k / 2) + 1 := by omega
            have hmod16 : (4 * (2 * (k / 2) + 1) * 6611719866 : ℕ) % 16 = 8 := by
              rw [show 6611719866 = 2 * 3305859933 by norm_num]
              have : 4 * (2 * (k / 2) + 1) * (2 * 3305859933) =
                  16 * ((k / 2) * 3305859933 + 1652929966) + 8 := by ring
              omega
            omega
          exact no_primitive_sol_mod16 hd_mod4 hc_mod16 hcop heq
        have hkill34 : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ 6611719866 → ¬ q ^ 2 ∣ 6611719866 → ¬ q ∣ d := by
          intro q hq hq4 hqn hq2n hqd
          have hqdZ : (q : ℤ) ∣ (d : ℤ) := by exact_mod_cast hqd
          have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
          obtain ⟨d₀, hd₀⟩ := hqd
          have hq_ndvd_d0 : ¬ q ∣ d₀ := fun h =>
            hno_sq q hq (dvd_trans (by rw [hd₀, pow_two]; exact mul_dvd_mul_left q h) hd_dvd)
          have hqcZ : (q : ℤ) ∣ (cN : ℤ) := by
            have hdiv : (q : ℤ) ∣ (d₀ : ℤ) * (cN : ℤ) := by
              obtain ⟨m, hm⟩ := hqn
              have hdiv_d : (d : ℤ) * (cN : ℤ) = (q : ℤ) * ((q : ℤ) * (4 * (m : ℤ) ^ 2)) := by
                rw [hdc, show (6611719866 : ℤ) = (q : ℤ) * (m : ℤ) by exact_mod_cast hm]; ring
              have hq0Z : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
              have hmul : (q : ℤ) * ((d₀ : ℤ) * (cN : ℤ)) =
                  (q : ℤ) * ((q : ℤ) * (4 * (m : ℤ) ^ 2)) := by
                calc (q : ℤ) * ((d₀ : ℤ) * (cN : ℤ)) = (d : ℤ) * (cN : ℤ) := by
                      rw [hd₀, Nat.cast_mul]; ring
                  _ = (q : ℤ) * ((q : ℤ) * (4 * (m : ℤ) ^ 2)) := hdiv_d
              exact ⟨4 * (m : ℤ) ^ 2, mul_left_cancel₀ hq0Z hmul⟩
            exact (hqZ.dvd_or_dvd hdiv).resolve_left (fun hdZ => hq_ndvd_d0 (Int.natCast_dvd.mp hdZ))
          exact no_primitive_sol_dual_of_prime_mod_four_eq_three hq hq4
            (by exact_mod_cast hqn) (fun (hsq : (q : ℤ) ^ 2 ∣ (6611719866 : ℤ)) =>
              hq2n (Int.natCast_dvd.mp hsq))
            hqdZ hqcZ hdc hcop heq
        have hno3 : ¬ 3 ∣ d := hkill34 3 hp3 (by norm_num) (by norm_num) (by norm_num)
        have hno31 : ¬ 31 ∣ d := hkill34 31 hp31 (by norm_num) (by norm_num) (by norm_num)
        have hd_rest : d ∣ 17 * 449 * 4657 := by
          have h1 : d ∣ 3 * 17 * 31 * 449 * 4657 :=
            (hp2.coprime_iff_not_dvd.mpr hno2).symm.dvd_of_dvd_mul_left
              (by simpa [show 2 * (3 * 17 * 31 * 449 * 4657) = 6611719866 by norm_num] using hd_dvd)
          have h2 : d ∣ 17 * 31 * 449 * 4657 :=
            (hp3.coprime_iff_not_dvd.mpr hno3).symm.dvd_of_dvd_mul_left
              (by simpa [mul_assoc] using h1)
          have h3 : d ∣ 31 * (17 * 449 * 4657) := by simpa [mul_comm, mul_assoc, mul_left_comm] using h2
          exact (hp31.coprime_iff_not_dvd.mpr hno31).symm.dvd_of_dvd_mul_left h3
        have h17_iff_449 : 17 ∣ d ↔ 449 ∣ d := by
          have hp1 : (∏ p ∈ ({17, 449, 4657} : Finset ℕ), p) = 17 * 449 * 4657 := by decide
          have hd_eq := dvd_prod_primes_eq (S := {17, 449, 4657}) (by
            intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl <;> norm_num) (d := d) (by rw [hp1]; exact hd_rest)
          have hmod3_ne2 : d % 3 ≠ 2 := fun hmod =>
            no_primitive_sol_dual_6611719866_mod3 hd_rest hdc hmod hcop heq
          rw [hd_eq,
              Finset.prod_insert (by decide : 17 ∉ ({449, 4657} : Finset ℕ)),
              Finset.prod_insert (by decide : 449 ∉ ({4657} : Finset ℕ)),
              Finset.prod_singleton] at hmod3_ne2
          by_cases h17d : 17 ∣ d <;> by_cases h449d : 449 ∣ d <;> by_cases h4657d : 4657 ∣ d
          all_goals simp only [h17d, h449d, h4657d, ↓reduceIte] at hmod3_ne2 ⊢
          all_goals first | exact ⟨fun _ => h449d, fun _ => h17d⟩ | (exfalso; norm_num at hmod3_ne2)
        refine ⟨hpar_eq 2 hp2 hno2, hpar_eq 3 hp3 hno3, hpar_eq 31 hp31 hno31, ?_⟩
        by_cases h17d : 17 ∣ d
        · have h449d := h17_iff_449.mp h17d
          have a17 := hpar_dvd 17 hp17 h17d
          have a449 := hpar_dvd 449 hp449 h449d
          rcases mul_zmod2_cases (padicParity 17 (alphaDualHom hnQ (.some X Y hns)).toMul) with h17e | h17e <;>
          rcases mul_zmod2_cases (padicParity 449 (alphaDualHom hnQ (.some X Y hns)).toMul) with h449e | h449e
          · exact absurd h17e a17
          · exact absurd h17e a17
          · exact absurd h449e a449
          · rw [h17e, h449e]
        · have h449d : ¬ 449 ∣ d := fun h => h17d (h17_iff_449.mpr h)
          rw [hpar_eq 17 hp17 h17d, hpar_eq 449 hp449 h449d]
  let u : Set.range (alphaDualHom hnQ) → ℚˣ :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose
  have hu : ∀ y, QuotientGroup.mk (u y) = y.1.toMul :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose_spec
  let f : Set.range (alphaDualHom hnQ) → Bool × Bool :=
    fun y => (decide (padicParity 17 (QuotientGroup.mk (u y)) = 1),
              decide (padicParity 4657 (QuotientGroup.mk (u y)) = 1))
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    have hpar17 := mul_zmod2_eq_of_decide_eq _ _ (congrArg Prod.fst h)
    have hpar4657 := mul_zmod2_eq_of_decide_eq _ _ (congrArg Prod.snd h)
    have hr_y : ∀ y : Set.range (alphaDualHom hnQ),
        padicParity 2 (QuotientGroup.mk (u y)) = 1 ∧
        padicParity 3 (QuotientGroup.mk (u y)) = 1 ∧
        padicParity 31 (QuotientGroup.mk (u y)) = 1 ∧
        padicParity 449 (QuotientGroup.mk (u y)) = padicParity 17 (QuotientGroup.mk (u y)) := by
      rintro ⟨z, Q, rfl⟩
      have hr := hQ_rules Q
      rw [hu ⟨alphaDualHom hnQ Q, Q, rfl⟩, hr.1, hr.2.1, hr.2.2.1, ← hr.2.2.2]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have hpar2 : padicParity 2 (QuotientGroup.mk (u y₁)) = padicParity 2 (QuotientGroup.mk (u y₂)) := by
      rw [(hr_y y₁).1, (hr_y y₂).1]
    have hpar3 : padicParity 3 (QuotientGroup.mk (u y₁)) = padicParity 3 (QuotientGroup.mk (u y₂)) := by
      rw [(hr_y y₁).2.1, (hr_y y₂).2.1]
    have hpar31 : padicParity 31 (QuotientGroup.mk (u y₁)) = padicParity 31 (QuotientGroup.mk (u y₂)) := by
      rw [(hr_y y₁).2.2.1, (hr_y y₂).2.2.1]
    have hpar449 : padicParity 449 (QuotientGroup.mk (u y₁)) = padicParity 449 (QuotientGroup.mk (u y₂)) := by
      rw [(hr_y y₁).2.2.2, (hr_y y₂).2.2.2, hpar17]
    let v : ℚˣ := (u y₁)⁻¹ * u y₂
    have hv_pos : 0 < (v : ℚ) := by
      obtain ⟨Q₁, hQ₁⟩ := y₁.2; obtain ⟨Q₂, hQ₂⟩ := y₂.2
      have hpos1 : (QuotientGroup.mk (u y₁) : SqClass) =
          QuotientGroup.mk (Units.mk0 (alphaDual 6611719866 Q₁) (alphaDual_ne_zero _ _)) := by
        rw [hu y₁, ← hQ₁]; rfl
      have hpos2 : (QuotientGroup.mk (u y₂) : SqClass) =
          QuotientGroup.mk (Units.mk0 (alphaDual 6611719866 Q₂) (alphaDual_ne_zero _ _)) := by
        rw [hu y₂, ← hQ₂]; rfl
      have hpos_u : ∀ (y : ℚˣ) (Q : (EnDual (6611719866 : ℚ)).toAffine.Point),
          (QuotientGroup.mk y : SqClass) =
            QuotientGroup.mk (Units.mk0 (alphaDual 6611719866 Q) (alphaDual_ne_zero _ _)) →
          0 < (y : ℚ) := by
        intro y Q hy
        rw [quotient_mk_eq_iff_sqEquiv] at hy
        obtain ⟨r, hr0, hr⟩ := hy
        rw [Units.val_mk0] at hr
        rw [hr]
        exact mul_pos (alphaDual_pos 6611719866 hnQ Q) (sq_pos_of_ne_zero hr0)
      rw [show (v : ℚ) = ((u y₁ : ℚ)⁻¹ * (u y₂ : ℚ)) by simp [v]]
      exact mul_pos (inv_pos.mpr (hpos_u (u y₁) Q₁ hpos1)) (hpos_u (u y₂) Q₂ hpos2)
    have hv_even : ∀ r : ℕ, r.Prime → Even (padicValRat r (v : ℚ)) := by
      intro r hr
      rw [← padicParity_mk_eq_one_iff hr]
      have hmul : padicParity r (QuotientGroup.mk v) =
          (padicParity r (QuotientGroup.mk (u y₁)))⁻¹ * padicParity r (QuotientGroup.mk (u y₂)) := by
        rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv]
      rw [hmul]
      by_cases hr2 : r = 2
      · subst hr2; rw [hpar2, inv_mul_cancel]
      · by_cases hr3 : r = 3
        · subst hr3; rw [hpar3, inv_mul_cancel]
        · by_cases hr17 : r = 17
          · subst hr17; rw [hpar17, inv_mul_cancel]
          · by_cases hr31 : r = 31
            · subst hr31; rw [hpar31, inv_mul_cancel]
            · by_cases hr449 : r = 449
              · subst hr449; rw [hpar449, inv_mul_cancel]
              · by_cases hr4657 : r = 4657
                · subst hr4657; rw [hpar4657, inv_mul_cancel]
                · obtain ⟨Q₁, hQ₁⟩ := y₁.2; obtain ⟨Q₂, hQ₂⟩ := y₂.2
                  have hr_S : r ∉ S := by
                    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨hr2, hr3, hr17, hr31, hr449, hr4657⟩
                  have hpar_Q : ∀ Q : (EnDual (6611719866 : ℚ)).toAffine.Point,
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
      ≤ Nat.card (Bool × Bool) := Nat.card_le_card_of_injective f hf
    _ = 4 := by norm_num [Nat.card_prod]

/-- Exact Mordell–Weil rank of `E_6611719866`: `mwRank 6611719866 = 6`. -/
theorem mwRank_6611719866_eq_six : mwRank 6611719866 = 6 := by
  have h1 := card_range_alphaHom_6611719866_le_64
  have h2 := card_range_alphaDualHom_6611719866_le_4
  have hbound : 4 * 2 ^ mwRank 6611719866 ≤ 256 := by
    calc 4 * 2 ^ mwRank 6611719866
        ≤ Nat.card (Set.range (alphaHom (by norm_num : (6611719866 : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by norm_num : (6611719866 : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le 6611719866 (by norm_num)
      _ ≤ 64 * 4 := Nat.mul_le_mul h1 h2
      _ = 256 := by norm_num
  have hpow : 2 ^ mwRank 6611719866 ≤ 64 := by omega
  have hle6 : mwRank 6611719866 ≤ 6 := by
    by_contra hgt
    have hge7 : 7 ≤ mwRank 6611719866 := by omega
    have h128 : 128 ≤ 2 ^ mwRank 6611719866 :=
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ mwRank 6611719866 := Nat.pow_le_pow_right (by norm_num) hge7
    omega
  exact le_antisymm hle6 mwRank_6611719866_ge_six

theorem twoIsogenyShaBound_6611719866_eq_one :
    twoIsogenyShaBound 6611719866 64 4 = 1 :=
  twoIsogenyShaBound_eq_one_of_lt
    (by rw [mwRank_6611719866_eq_six]; norm_num)
    (by rw [mwRank_6611719866_eq_six]; norm_num)

end ExactRankSixCurve

end Bsd389a1

