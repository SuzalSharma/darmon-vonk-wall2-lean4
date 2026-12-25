import Bsd389a1.ExactRankTwoMoreCurves
import Bsd389a1.ExactRankThreeE1254

/-!
# Exact Mordell-Weil Rank 4 for `E_29274`

Formalizes the congruent number curve `E_29274 : y^2 = x^3 - 29274^2 x`
(`29274 = 2 * 3 * 7 * 17 * 41`) with four rational points:
- `E29274_P1 = (41328, 5930568)`
- `E29274_P2 = (274176, 142742880)`
- `E29274_P3 = (59532, 12647844)`
- `E29274_P4 = (485809 / 16, 89874665 / 64)`

Proves:
- `E29274_rank_ge_four : LinearIndependent ℤ ![E29274_P1, E29274_P2, E29274_P3, E29274_P4]`
- `mwRank_29274_ge_four : 4 ≤ mwRank 29274`
- `E29274_regulator_pos : 0 < bsdRegulator 29274 ![E29274_P1, E29274_P2, E29274_P3, E29274_P4]`
- `isCongruentNumber_29274 : IsCongruentNumber 29274`
- `mwRank_29274_eq_four : mwRank 29274 = 4`
-/

namespace Bsd389a1

open WeierstrassCurve

section RankFourLowerBound

noncomputable def E29274_P1 : (En (29274 : ℚ)).toAffine.Point :=
  .some 41328 5930568 (En_nonsingular_of_eq (by norm_num) (by norm_num))

noncomputable def E29274_P2 : (En (29274 : ℚ)).toAffine.Point :=
  .some 274176 142742880 (En_nonsingular_of_eq (by norm_num) (by norm_num))

noncomputable def E29274_P3 : (En (29274 : ℚ)).toAffine.Point :=
  .some 59532 12647844 (En_nonsingular_of_eq (by norm_num) (by norm_num))

noncomputable def E29274_P4 : (En (29274 : ℚ)).toAffine.Point :=
  .some (485809 / 16) (89874665 / 64) (En_nonsingular_of_eq (by norm_num) (by norm_num))

private lemma sqEquiv_symm_29274 {a b : ℚ} (h : SqEquiv a b) : SqEquiv b a := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero hc, by field_simp [hc]⟩

private lemma alphaHom_ne_of_not_sqEquiv_29274 {n : ℚ} (hn : n ≠ 0)
    (P T : (En n).toAffine.Point) (h : ¬ SqEquiv (alpha n P) (alpha n T)) :
    alphaHom hn P ≠ alphaHom hn T := by
  intro heq
  exact h ((alphaHom_eq_iff hn P T).mp heq)

private lemma alphaHom_add_ne_of_not_sqEquiv_29274 {n : ℚ} (hn : n ≠ 0)
    (P Q T : (En n).toAffine.Point) (h : ¬ SqEquiv (alpha n P * alpha n Q) (alpha n T)) :
    alphaHom hn (P + Q) ≠ alphaHom hn T := by
  intro heq
  have hsq := (alphaHom_eq_iff hn (P + Q) T).mp heq
  exact h ((sqEquiv_symm_29274 (alpha_add_sq_equiv hn P Q)).trans hsq)

private lemma alphaHom_add3_ne_of_not_sqEquiv_29274 {n : ℚ} (hn : n ≠ 0)
    (P Q R T : (En n).toAffine.Point)
    (h : ¬ SqEquiv (alpha n P * alpha n Q * alpha n R) (alpha n T)) :
    alphaHom hn (P + Q + R) ≠ alphaHom hn T := by
  intro heq
  have h12 := alpha_add_sq_equiv hn P Q
  have h123 := alpha_add_sq_equiv hn (P + Q) R
  have hmul : SqEquiv (alpha n (P + Q) * alpha n R) (alpha n P * alpha n Q * alpha n R) := by
    obtain ⟨c, hc, hce⟩ := h12
    exact ⟨c, hc, by rw [hce]; ring⟩
  have htot : SqEquiv (alpha n (P + Q + R)) (alpha n P * alpha n Q * alpha n R) :=
    h123.trans hmul
  have hsq := (alphaHom_eq_iff hn (P + Q + R) T).mp heq
  exact h ((sqEquiv_symm_29274 htot).trans hsq)

private lemma not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat {a b : ℚ} (_ha : a ≠ 0) (hb : b ≠ 0)
    {p : ℕ} (hp : p.Prime) (r : ℤ) (c : ℚ) (hndvd : ¬ (p : ℤ) ∣ r) (hc : c ≠ 0)
    (heq : a * b = (p : ℚ) * (r : ℚ) * c ^ 2) : ¬ SqEquiv a b := by
  intro ⟨u, hu, hab⟩
  have hsq : a * b = (b * u) ^ 2 := by rw [hab]; ring
  have hbu : b * u ≠ 0 := mul_ne_zero hb hu
  have : Fact p.Prime := ⟨hp⟩
  have hvp_even : padicValRat p (a * b) = 2 * padicValRat p (b * u) := by
    rw [hsq, padicValRat.pow]
    push_cast; ring
  have hr0 : (r : ℚ) ≠ 0 := by
    intro hr0
    apply hndvd
    have : r = 0 := by exact_mod_cast hr0
    simp [this]
  have hpQ0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hvp_pr : padicValRat p ((p : ℚ) * (r : ℚ) * c ^ 2) = 1 + 2 * padicValRat p c := by
    rw [padicValRat.mul (mul_ne_zero hpQ0 hr0) (pow_ne_zero 2 hc),
        padicValRat.mul hpQ0 hr0, padicValRat.pow]
    have hvp_p : padicValRat p (p : ℚ) = 1 := padicValRat_prime_self' hp
    have hvp_r : padicValRat p (r : ℚ) = 0 := by
      simpa using padicValRat_int_zero_of_not_dvd' hp hndvd
    rw [hvp_p, hvp_r, add_zero]
    push_cast; ring
  rw [heq, hvp_pr] at hvp_even
  omega

private lemma E29274_alpha_P1 : alpha (29274 : ℚ) E29274_P1 = 41328 := by
  simpa [E29274_P1] using alpha_some_ne_zero (n := (29274 : ℚ)) (y := 5930568)
    (h := En_nonsingular_of_eq (by norm_num) (by norm_num)) (by norm_num)

private lemma E29274_alpha_P2 : alpha (29274 : ℚ) E29274_P2 = 274176 := by
  simpa [E29274_P2] using alpha_some_ne_zero (n := (29274 : ℚ)) (y := 142742880)
    (h := En_nonsingular_of_eq (by norm_num) (by norm_num)) (by norm_num)

private lemma E29274_alpha_P3 : alpha (29274 : ℚ) E29274_P3 = 59532 := by
  simpa [E29274_P3] using alpha_some_ne_zero (n := (29274 : ℚ)) (y := 12647844)
    (h := En_nonsingular_of_eq (by norm_num) (by norm_num)) (by norm_num)

private lemma E29274_alpha_P4 : alpha (29274 : ℚ) E29274_P4 = 485809 / 16 := by
  simpa [E29274_P4] using alpha_some_ne_zero (n := (29274 : ℚ)) (y := 89874665 / 64)
    (h := En_nonsingular_of_eq (by norm_num) (by norm_num)) (by norm_num)

private lemma E29274_alphaHom_P4 :
    alphaHom (by norm_num : (29274 : ℚ) ≠ 0) E29274_P4 = 0 := by
  rw [alphaHom_eq_zero_iff, E29274_alpha_P4]
  exact ⟨697 / 4, by norm_num, by norm_num⟩

/-- The four points `E29274_P1, E29274_P2, E29274_P3, E29274_P4` on `E_29274(ℚ)`
are `ℤ`-linearly independent. -/
theorem E29274_rank_ge_four :
    LinearIndependent ℤ ![E29274_P1, E29274_P2, E29274_P3, E29274_P4] := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hn : (0 : ℤ) < 29274 := by norm_num
  refine linearIndependent_of_deltaHom_descent hn
    ![E29274_P1, E29274_P2, E29274_P3, E29274_P4] ?_
  intro e he he0
  dsimp only
  let hnQ : (29274 : ℚ) ≠ 0 := by norm_num
  let T0 : (En (29274 : ℚ)).toAffine.Point := .some 0 0 (En_nonsingular_of_eq hnQ (by ring))
  let T1 : (En (29274 : ℚ)).toAffine.Point := .some 29274 0 (En_nonsingular_of_eq hnQ (by ring))
  let T2 : (En (29274 : ℚ)).toAffine.Point := .some (-29274) 0 (En_nonsingular_of_eq hnQ (by ring))
  have ha_0 : alpha (29274 : ℚ) 0 = 1 := alpha_zero 29274
  have ha_T0 : alpha (29274 : ℚ) T0 = -1 := by
    simpa [T0] using alpha_some_zero (29274 : ℚ) 0 (En_nonsingular_of_eq hnQ (by ring))
  have ha_T1 : alpha (29274 : ℚ) T1 = 29274 := by
    simpa [T1] using alpha_some_ne_zero (n := (29274 : ℚ)) (x := 29274) (y := 0)
      (by norm_num) (En_nonsingular_of_eq hnQ (by ring))
  have ha_T2 : alpha (29274 : ℚ) T2 = -29274 := by
    simpa [T2] using alpha_some_ne_zero (n := (29274 : ℚ)) (x := -29274) (y := 0)
      (by norm_num) (En_nonsingular_of_eq hnQ (by ring))
  have halpha_sep : ∀ Q : (En (29274 : ℚ)).toAffine.Point,
      alphaHom hnQ Q ≠ alphaHom hnQ 0 → alphaHom hnQ Q ≠ alphaHom hnQ T0 →
      alphaHom hnQ Q ≠ alphaHom hnQ T1 → alphaHom hnQ Q ≠ alphaHom hnQ T2 →
      deltaHom hnQ Q ≠ 0 ∧ deltaHom hnQ Q ≠ deltaHom hnQ T0 ∧
      deltaHom hnQ Q ≠ deltaHom hnQ T1 ∧ deltaHom hnQ Q ≠ deltaHom hnQ T2 := by
    intro Q h0 h1 h2 h3
    rw [map_zero] at h0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hd; exact h0 (congrArg Prod.fst hd)
    · intro hd; exact h1 (congrArg Prod.fst hd)
    · intro hd; exact h2 (congrArg Prod.fst hd)
    · intro hd; exact h3 (congrArg Prod.fst hd)
  have hsum : (∑ i : Fin 4, e i • (![E29274_P1, E29274_P2, E29274_P3, E29274_P4] : Fin 4 → _) i) =
      e 0 • E29274_P1 + e 1 • E29274_P2 + e 2 • E29274_P3 + e 3 • E29274_P4 := by
    simp [Fin.sum_univ_four, add_assoc]
  rw [hsum]
  have hsep3 : ∀ (e0 e1 e2 : ℤ), (e0 = 0 ∨ e0 = 1) → (e1 = 0 ∨ e1 = 1) → (e2 = 0 ∨ e2 = 1) →
      ¬ (e0 = 0 ∧ e1 = 0 ∧ e2 = 0) →
      let Q := e0 • E29274_P1 + e1 • E29274_P2 + e2 • E29274_P3
      alphaHom hnQ Q ≠ alphaHom hnQ 0 ∧ alphaHom hnQ Q ≠ alphaHom hnQ T0 ∧
      alphaHom hnQ Q ≠ alphaHom hnQ T1 ∧ alphaHom hnQ Q ≠ alphaHom hnQ T2 := by
    intro e0 e1 e2 h0 h1 h2 hne
    rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd ⟨rfl, rfl, rfl⟩ hne
    · simp only [zero_zsmul, one_zsmul, zero_add]
      refine ⟨alphaHom_ne_of_not_sqEquiv_29274 hnQ _ _ ?_,
        alphaHom_ne_of_not_sqEquiv_29274 hnQ _ _ ?_,
        alphaHom_ne_of_not_sqEquiv_29274 hnQ _ _ ?_,
        alphaHom_ne_of_not_sqEquiv_29274 hnQ _ _ ?_⟩
      · rw [E29274_alpha_P3, ha_0]
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp3 41 22
          (by decide) (by norm_num) (by norm_num)
      · rw [E29274_alpha_P3, ha_T0]
        exact fun h => not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 h)
      · rw [E29274_alpha_P3, ha_T1]
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp2 119 2706
          (by decide) (by norm_num) (by norm_num)
      · rw [E29274_alpha_P3, ha_T2]
        exact fun h => not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 h)
    · simp only [zero_zsmul, one_zsmul, zero_add, add_zero]
      refine ⟨alphaHom_ne_of_not_sqEquiv_29274 hnQ _ _ ?_,
        alphaHom_ne_of_not_sqEquiv_29274 hnQ _ _ ?_,
        alphaHom_ne_of_not_sqEquiv_29274 hnQ _ _ ?_,
        alphaHom_ne_of_not_sqEquiv_29274 hnQ _ _ ?_⟩
      · rw [E29274_alpha_P2, ha_0]
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp7 17 48
          (by decide) (by norm_num) (by norm_num)
      · rw [E29274_alpha_P2, ha_T0]
        exact fun h => not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 h)
      · rw [E29274_alpha_P2, ha_T1]
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp2 123 5712
          (by decide) (by norm_num) (by norm_num)
      · rw [E29274_alpha_P2, ha_T2]
        exact fun h => not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 h)
    · simp only [zero_zsmul, one_zsmul, zero_add]
      refine ⟨alphaHom_add_ne_of_not_sqEquiv_29274 hnQ _ _ _ ?_,
        alphaHom_add_ne_of_not_sqEquiv_29274 hnQ _ _ _ ?_,
        alphaHom_add_ne_of_not_sqEquiv_29274 hnQ _ _ _ ?_,
        alphaHom_add_ne_of_not_sqEquiv_29274 hnQ _ _ _ ?_⟩
      · rw [E29274_alpha_P2, E29274_alpha_P3, ha_0]
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp3 4879 1056
          (by decide) (by norm_num) (by norm_num)
      · rw [E29274_alpha_P2, E29274_alpha_P3, ha_T0]
        exact fun h => not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 h)
      · rw [E29274_alpha_P2, E29274_alpha_P3, ha_T1]
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp2 1 15456672
          (by decide) (by norm_num) (by norm_num)
      · rw [E29274_alpha_P2, E29274_alpha_P3, ha_T2]
        exact fun h => not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 h)
    · simp only [zero_zsmul, one_zsmul, add_zero]
      refine ⟨alphaHom_ne_of_not_sqEquiv_29274 hnQ _ _ ?_,
        alphaHom_ne_of_not_sqEquiv_29274 hnQ _ _ ?_,
        alphaHom_ne_of_not_sqEquiv_29274 hnQ _ _ ?_,
        alphaHom_ne_of_not_sqEquiv_29274 hnQ _ _ ?_⟩
      · rw [E29274_alpha_P1, ha_0]
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp7 41 12
          (by decide) (by norm_num) (by norm_num)
      · rw [E29274_alpha_P1, ha_T0]
        exact fun h => not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 h)
      · rw [E29274_alpha_P1, ha_T1]
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp2 51 3444
          (by decide) (by norm_num) (by norm_num)
      · rw [E29274_alpha_P1, ha_T2]
        exact fun h => not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 h)
    · simp only [zero_zsmul, one_zsmul, add_zero]
      refine ⟨alphaHom_add_ne_of_not_sqEquiv_29274 hnQ _ _ _ ?_,
        alphaHom_add_ne_of_not_sqEquiv_29274 hnQ _ _ _ ?_,
        alphaHom_add_ne_of_not_sqEquiv_29274 hnQ _ _ _ ?_,
        alphaHom_add_ne_of_not_sqEquiv_29274 hnQ _ _ _ ?_⟩
      · rw [E29274_alpha_P1, E29274_alpha_P3, ha_0]
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp3 7 10824
          (by decide) (by norm_num) (by norm_num)
      · rw [E29274_alpha_P1, E29274_alpha_P3, ha_T0]
        exact fun h => not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 h)
      · rw [E29274_alpha_P1, E29274_alpha_P3, ha_T1]
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp2 697 227304
          (by decide) (by norm_num) (by norm_num)
      · rw [E29274_alpha_P1, E29274_alpha_P3, ha_T2]
        exact fun h => not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 h)
    · simp only [zero_zsmul, one_zsmul, add_zero]
      refine ⟨alphaHom_add_ne_of_not_sqEquiv_29274 hnQ _ _ _ ?_,
        alphaHom_add_ne_of_not_sqEquiv_29274 hnQ _ _ _ ?_,
        alphaHom_add_ne_of_not_sqEquiv_29274 hnQ _ _ _ ?_,
        alphaHom_add_ne_of_not_sqEquiv_29274 hnQ _ _ _ ?_⟩
      · rw [E29274_alpha_P1, E29274_alpha_P2, ha_0]
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp17 41 4032
          (by decide) (by norm_num) (by norm_num)
      · rw [E29274_alpha_P1, E29274_alpha_P2, ha_T0]
        exact fun h => not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 h)
      · rw [E29274_alpha_P1, E29274_alpha_P2, ha_T1]
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp2 21 2810304
          (by decide) (by norm_num) (by norm_num)
      · rw [E29274_alpha_P1, E29274_alpha_P2, ha_T2]
        exact fun h => not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 h)
    · simp only [one_zsmul]
      refine ⟨alphaHom_add3_ne_of_not_sqEquiv_29274 hnQ _ _ _ _ ?_,
        alphaHom_add3_ne_of_not_sqEquiv_29274 hnQ _ _ _ _ ?_,
        alphaHom_add3_ne_of_not_sqEquiv_29274 hnQ _ _ _ _ ?_,
        alphaHom_add3_ne_of_not_sqEquiv_29274 hnQ _ _ _ _ ?_⟩
      · rw [E29274_alpha_P1, E29274_alpha_P2, E29274_alpha_P3, ha_0]
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp3 17 3636864
          (by decide) (by norm_num) (by norm_num)
      · rw [E29274_alpha_P1, E29274_alpha_P2, E29274_alpha_P3, ha_T0]
        exact fun h => not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 h)
      · rw [E29274_alpha_P1, E29274_alpha_P2, E29274_alpha_P3, ha_T1]
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp2 287 185480064
          (by decide) (by norm_num) (by norm_num)
      · rw [E29274_alpha_P1, E29274_alpha_P2, E29274_alpha_P3, ha_T2]
        exact fun h => not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 h)
  by_cases h3 : e 3 = 0
  · have hne : ¬ (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0) := by
      rintro ⟨h0, h1, h2⟩
      apply he0
      ext i; fin_cases i <;> assumption
    obtain ⟨s0, s1, s2, s3⟩ := hsep3 (e 0) (e 1) (e 2) (he 0) (he 1) (he 2) hne
    rw [h3, zero_zsmul, add_zero]
    exact halpha_sep _ s0 s1 s2 s3
  · have he3 : e 3 = 1 := (he 3).resolve_left h3
    by_cases h123 : e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0
    · rcases h123 with ⟨h0, h1, h2⟩
      simp only [h0, h1, h2, he3, zero_zsmul, one_zsmul, zero_add]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro heq
        have hb : betaHom hnQ E29274_P4 = 0 := congrArg Prod.snd heq
        have hsq := (betaHom_eq_zero_iff hnQ E29274_P4).mp hb
        simp only [E29274_P4, beta_some_ne_n (by norm_num : (485809 / 16 : ℚ) ≠ 29274)] at hsq
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp17 41 (5 / 4)
          (by decide) (by norm_num) (by norm_num) hsq
      · intro heq
        have ha : alphaHom hnQ E29274_P4 = alphaHom hnQ T0 := congrArg Prod.fst heq
        have hsq := (alphaHom_eq_iff hnQ E29274_P4 T0).mp ha
        rw [E29274_alpha_P4, ha_T0] at hsq
        exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 hsq)
      · intro heq
        have ha : alphaHom hnQ E29274_P4 = alphaHom hnQ T1 := congrArg Prod.fst heq
        have hsq := (alphaHom_eq_iff hnQ E29274_P4 T1).mp ha
        rw [E29274_alpha_P4, ha_T1] at hsq
        exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq_rat (by norm_num) (by norm_num) hp2 14637 (697 / 4)
          (by decide) (by norm_num) (by norm_num) hsq
      · intro heq
        have ha : alphaHom hnQ E29274_P4 = alphaHom hnQ T2 := congrArg Prod.fst heq
        have hsq := (alphaHom_eq_iff hnQ E29274_P4 T2).mp ha
        rw [E29274_alpha_P4, ha_T2] at hsq
        exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_29274 hsq)
    · obtain ⟨s0, s1, s2, s3⟩ := hsep3 (e 0) (e 1) (e 2) (he 0) (he 1) (he 2) h123
      have haddP4 : alphaHom hnQ (e 0 • E29274_P1 + e 1 • E29274_P2 + e 2 • E29274_P3 + e 3 • E29274_P4) =
          alphaHom hnQ (e 0 • E29274_P1 + e 1 • E29274_P2 + e 2 • E29274_P3) := by
        rw [map_add, he3, one_zsmul, E29274_alphaHom_P4, add_zero]
      refine halpha_sep _ ?_ ?_ ?_ ?_ <;> rw [haddP4] <;> assumption

/-- `4 ≤ mwRank 29274`. -/
theorem mwRank_29274_ge_four : 4 ≤ mwRank 29274 :=
  mwRank_ge_of_linearIndependent (by norm_num)
    ![E29274_P1, E29274_P2, E29274_P3, E29274_P4] E29274_rank_ge_four

/-- `0 < bsdRegulator 29274 ![E29274_P1, E29274_P2, E29274_P3, E29274_P4]`. -/
theorem E29274_regulator_pos :
    0 < bsdRegulator 29274 ![E29274_P1, E29274_P2, E29274_P3, E29274_P4] :=
  bsdRegulator_pos (n := 29274) (by norm_num)
    ![E29274_P1, E29274_P2, E29274_P3, E29274_P4] E29274_rank_ge_four

/-- `29274` is a congruent number. -/
theorem isCongruentNumber_29274 : IsCongruentNumber 29274 := by
  rw [congruent_iff_exists_non_two_torsion 29274 (by norm_num)]
  refine ⟨E29274_P1, fun h2 => ?_⟩
  have h00 := (Fintype.linearIndependent_iff.mp E29274_rank_ge_four) ![2, 0, 0, 0] (by
    simpa [Fin.sum_univ_four, two_zsmul] using h2) 0
  norm_num at h00

end RankFourLowerBound

section RankFourUpperBound

private lemma no_primitive_sol_29274_dual_d17 {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = 17 * U ^ 4 + 201639312 * V ^ 4) : False := by
  have hp17Z : Prime (17 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
  have h17W : (17 : ℤ) ∣ W ^ 2 := ⟨U ^ 4 + 11861136 * V ^ 4, by linarith⟩
  obtain ⟨W₁, rfl⟩ := hp17Z.dvd_of_dvd_pow h17W
  have heq1 : 17 * W₁ ^ 2 = U ^ 4 + 11861136 * V ^ 4 := by linarith
  have hz := congrArg (Int.cast : ℤ → ZMod 17) heq1
  push_cast at hz
  have h170 : (17 : ZMod 17) = 0 := by decide
  have hmod : (11861136 : ZMod 17) = 15 := by decide
  simp only [h170, zero_mul, hmod] at hz
  have hUV : (U : ZMod 17) = 0 ∧ (V : ZMod 17) = 0 :=
    (by decide : ∀ u v : ZMod 17, 0 = u ^ 4 + 15 * v ^ 4 → u = 0 ∧ v = 0) _ _ hz
  have h17U : (17 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 17).mp hUV.1
  have h17V : (17 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 17).mp hUV.2
  have hunit : IsUnit (17 : ℤ) := hcop.isUnit_of_dvd' h17U h17V
  rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h

private lemma no_primitive_sol_29274_dual_d41 {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = 41 * U ^ 4 + 83606544 * V ^ 4) : False := by
  have hp41Z : Prime (41 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
  have h41W : (41 : ℤ) ∣ W ^ 2 := ⟨U ^ 4 + 2039184 * V ^ 4, by linarith⟩
  obtain ⟨W₁, rfl⟩ := hp41Z.dvd_of_dvd_pow h41W
  have heq1 : 41 * W₁ ^ 2 = U ^ 4 + 2039184 * V ^ 4 := by linarith
  have hz := congrArg (Int.cast : ℤ → ZMod 41) heq1
  push_cast at hz
  have h410 : (41 : ZMod 41) = 0 := by decide
  have hmod : (2039184 : ZMod 41) = 8 := by decide
  simp only [h410, zero_mul, hmod] at hz
  have hUV : (U : ZMod 41) = 0 ∧ (V : ZMod 41) = 0 :=
    (by decide : ∀ u v : ZMod 41, 0 = u ^ 4 + 8 * v ^ 4 → u = 0 ∧ v = 0) _ _ hz
  have h41U : (41 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 41).mp hUV.1
  have h41V : (41 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 41).mp hUV.2
  have hunit : IsUnit (41 : ℤ) := hcop.isUnit_of_dvd' h41U h41V
  rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h

private lemma no_primitive_sol_29274_primary_d17 {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = 17 * U ^ 4 + (-50409828) * V ^ 4) : False := by
  have hp17Z : Prime (17 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
  have h17W : (17 : ℤ) ∣ W ^ 2 := ⟨U ^ 4 - 2965284 * V ^ 4, by linarith⟩
  obtain ⟨W₁, rfl⟩ := hp17Z.dvd_of_dvd_pow h17W
  have heq1 : 17 * W₁ ^ 2 = U ^ 4 - 2965284 * V ^ 4 := by linarith
  have hz := congrArg (Int.cast : ℤ → ZMod 17) heq1
  push_cast at hz
  have h170 : (17 : ZMod 17) = 0 := by decide
  have hmod : (2965284 : ZMod 17) = 8 := by decide
  simp only [h170, zero_mul, hmod] at hz
  have hUV : (U : ZMod 17) = 0 ∧ (V : ZMod 17) = 0 :=
    (by decide : ∀ u v : ZMod 17, 0 = u ^ 4 - 8 * v ^ 4 → u = 0 ∧ v = 0) _ _ hz
  have h17U : (17 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 17).mp hUV.1
  have h17V : (17 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 17).mp hUV.2
  have hunit : IsUnit (17 : ℤ) := hcop.isUnit_of_dvd' h17U h17V
  rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h

private lemma alphaDual_29274_even_237_and_17_iff_41 (Q : (EnDual (29274 : ℚ)).toAffine.Point) :
    Even (padicValRat 2 (alphaDual 29274 Q)) ∧
    Even (padicValRat 3 (alphaDual 29274 Q)) ∧
    Even (padicValRat 7 (alphaDual 29274 Q)) ∧
    (Even (padicValRat 17 (alphaDual 29274 Q)) ↔ Even (padicValRat 41 (alphaDual 29274 Q))) := by
  have hp17 : Nat.Prime 17 := by norm_num
  have hp41 : Nat.Prime 41 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  let S : Finset ℕ := {2, 3, 7, 17, 41}
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact hp7
    · exact hp17
    · exact hp41
  have hsupp : ∀ Q' : (EnDual (29274 : ℚ)).toAffine.Point, ∀ p : ℕ, p.Prime → p ∉ S →
      Even (padicValRat p (alphaDual 29274 Q')) := by
    intro Q' p hp hpS
    have hmem := alphaDualHom_mem_Q_S_2 (n := 29274) (by norm_num) Q'
    have hp_sup : p ∉ supportPrimes 29274 := by
      intro hs
      apply hpS
      rw [supportPrimes, Nat.mem_primeFactors] at hs
      have hdvd : p ∣ 2 ^ 2 * 3 * 7 * 17 * 41 := by simpa using hs.2.1
      rcases hp.dvd_mul.mp hdvd with h23717 | h41d
      · rcases hp.dvd_mul.mp h23717 with h237 | h17d
        · rcases hp.dvd_mul.mp h237 with h23 | h7d
          · rcases hp.dvd_mul.mp h23 with h2d | h3d
            · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2d)]; simp [S]
            · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3d]; simp [S]
          · rw [(Nat.prime_dvd_prime_iff_eq hp hp7).mp h7d]; simp [S]
        · rw [(Nat.prime_dvd_prime_iff_eq hp hp17).mp h17d]; simp [S]
      · rw [(Nat.prime_dvd_prime_iff_eq hp hp41).mp h41d]; simp [S]
    have hpar := hmem p hp hp_sup
    change padicParity p (QuotientGroup.mk _) = 1 at hpar
    rwa [padicParity_mk_eq_one_iff hp, Units.val_mk0] at hpar
  obtain ⟨r, hr0, ha_eq⟩ := dual_sqClass_oddSupport_equation (n := 29274) (by norm_num) S hS hsupp Q
  let d : ℕ := oddSupportProd S (alphaDual 29274 Q)
  have hd_pos : 0 < d := oddSupportProd_pos hS _
  have hd_dvd : d ∣ 29274 := by
    simpa [S] using oddSupportProd_dvd_prod S (alphaDual 29274 Q)
  have hnot_one : ∀ q : ℕ, q.Prime → q ∣ d → 1 = (d : ℚ) * r ^ 2 → False := by
    intro q hq_prime hq_dvd_d h1
    have hlt := congrArg (padicValRat q) h1
    have : Fact q.Prime := ⟨hq_prime⟩
    obtain ⟨m, hm_eq⟩ := id hq_dvd_d
    have hq_ndvd_m : ¬ (q : ℤ) ∣ (m : ℤ) := by
      intro hmZ
      have hmN : q ∣ m := Int.natCast_dvd.mp hmZ
      have hq2 : q ^ 2 ∣ 29274 :=
        dvd_trans (by rw [hm_eq, pow_two]; exact mul_dvd_mul_left q hmN) hd_dvd
      have hq_n : q ∣ 2 * 3 * 7 * 17 * 41 := by simpa using dvd_trans hq_dvd_d hd_dvd
      have hq_cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 17 ∨ q = 41 := by
        rcases hq_prime.dvd_mul.mp hq_n with h23717 | h41d
        · rcases hq_prime.dvd_mul.mp h23717 with h237 | h17d
          · rcases hq_prime.dvd_mul.mp h237 with h23 | h7d
            · rcases hq_prime.dvd_mul.mp h23 with h2d | h3d
              · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp h2d)
              · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp h3d))
            · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime hp7).mp h7d)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime hp17).mp h17d))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq_prime hp41).mp h41d))))
      rcases hq_cases with rfl | rfl | rfl | rfl | rfl <;> norm_num at hq2
    have hm_pos : 0 < m := by
      by_contra hm0; have : m = 0 := by omega
      rw [this, mul_zero] at hm_eq; omega
    have hmQ0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    have hvm : padicValRat q (m : ℚ) = 0 := by
      simpa using padicValRat_int_zero_of_not_dvd' hq_prime hq_ndvd_m
    rw [show (d : ℚ) * r ^ 2 = (q : ℚ) * ((m : ℚ) * r ^ 2) by rw [hm_eq, Nat.cast_mul]; ring,
        padicValRat.mul (by exact_mod_cast hq_prime.ne_zero) (mul_ne_zero hmQ0 (pow_ne_zero 2 hr0)),
        padicValRat.mul hmQ0 (pow_ne_zero 2 hr0),
        padicValRat_prime_self' hq_prime,
        hvm, padicValRat.pow, padicValRat.one] at hlt
    push_cast at hlt; omega
  have h237_false : ∀ q : ℕ, q ∈ ({2, 3, 7} : Finset ℕ) → q ∣ d → False := by
    intro q hq_mem hq_dvd_d
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (29274 : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      have hqp : q.Prime := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
        rcases hq_mem with rfl | rfl | rfl <;> [exact Nat.prime_two; exact Nat.prime_three; exact hp7]
      exact hnot_one q hqp hq_dvd_d ha_eq
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq
        have hqp : q.Prime := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
          rcases hq_mem with rfl | rfl | rfl <;> [exact Nat.prime_two; exact Nat.prime_three; exact hp7]
        exact hnot_one q hqp hq_dvd_d ha_eq
      · have ha_eq' : X = (d : ℚ) * r ^ 2 := by
          simpa only [d, alphaDual_some_ne_zero hX] using ha_eq
        have hcurve := (EnDual_equation_iff 29274 X Y).mp hns.1
        obtain ⟨cN, hcN⟩ := dvd_trans hd_dvd (show 29274 ∣ 4 * 29274 ^ 2 by norm_num)
        have hdc : (d : ℤ) * (cN : ℤ) = 4 * 29274 ^ 2 := by exact_mod_cast hcN.symm
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := 29274) (d := d) (c := cN)
            (by exact_mod_cast hd_pos.ne') hdc
            (oddSupportProd_int_dvd_of_dvd_sq S hS _)
            hX hcurve hr0 ha_eq'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
        rcases hq_mem with rfl | rfl | rfl
        · have hd_mod4 : (d : ℤ) % 4 = 2 := by
            have h2d : 2 ∣ d := hq_dvd_d
            have h4ndvd : ¬ 4 ∣ d := fun h4 => absurd (dvd_trans h4 hd_dvd) (by norm_num)
            omega
          have hc_mod16 : (cN : ℤ) % 16 = 8 := by
            obtain ⟨d₁, hd₁⟩ := id hq_dvd_d
            have hd1_odd : d₁ % 2 = 1 := by
              have h4ndvd : ¬ 4 ∣ d := fun h4 => absurd (dvd_trans h4 hd_dvd) (by norm_num)
              omega
            have hcN_eq : d₁ * cN = 8 * 14637 ^ 2 :=
              mul_left_cancel₀ (by norm_num : 2 ≠ 0) (by
                calc 2 * (d₁ * cN) = d * cN := by rw [hd₁]; ring
                  _ = 4 * 29274 ^ 2 := hcN.symm
                  _ = 2 * (8 * 14637 ^ 2) := by norm_num)
            have hcop2 : Nat.Coprime 2 d₁ := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
            have h8c : 8 ∣ cN :=
              (hcop2.pow_left 3).dvd_of_dvd_mul_left ⟨14637 ^ 2, by simpa using hcN_eq⟩
            obtain ⟨c₁, hc₁⟩ := h8c
            have hc1_eq : d₁ * c₁ = 14637 ^ 2 :=
              mul_left_cancel₀ (by norm_num : 8 ≠ 0) (by
                calc 8 * (d₁ * c₁) = d₁ * (8 * c₁) := by ring
                  _ = d₁ * cN := by rw [hc₁]
                  _ = 8 * 14637 ^ 2 := hcN_eq)
            have hc1_odd : c₁ % 2 = 1 := by
              have hmod := congrArg (· % 2) hc1_eq
              simp [Nat.mul_mod, hd1_odd] at hmod
              omega
            rw [hc₁]; omega
          exact no_primitive_sol_mod16 hd_mod4 hc_mod16 hcop heq
        · have hd3 : (3 : ℤ) ∣ (d : ℤ) := by exact_mod_cast hq_dvd_d
          have hc3 : (3 : ℤ) ∣ (cN : ℤ) :=
            prime_dvd_cofactor_of_dvd_sqfree Nat.prime_three (by norm_num) (by norm_num)
              (by exact_mod_cast hd_dvd) hd3 hdc
          exact no_primitive_sol_dual_of_prime_mod_four_eq_three Nat.prime_three (by decide)
            (by norm_num) (by norm_num) hd3 hc3 hdc hcop heq
        · have hd7 : (7 : ℤ) ∣ (d : ℤ) := by exact_mod_cast hq_dvd_d
          have hc7 : (7 : ℤ) ∣ (cN : ℤ) :=
            prime_dvd_cofactor_of_dvd_sqfree hp7 (by norm_num) (by norm_num)
              (by exact_mod_cast hd_dvd) hd7 hdc
          exact no_primitive_sol_dual_of_prime_mod_four_eq_three hp7 (by decide)
            (by norm_num) (by norm_num) hd7 hc7 hdc hcop heq
  have h2_ev : Even (padicValRat 2 (alphaDual 29274 Q)) := by
    by_contra h2_odd
    exact h237_false 2 (by simp) ((prime_dvd_oddSupportProd_iff hS _ Nat.prime_two).mpr ⟨by simp [S], h2_odd⟩)
  have h3_ev : Even (padicValRat 3 (alphaDual 29274 Q)) := by
    by_contra h3_odd
    exact h237_false 3 (by simp) ((prime_dvd_oddSupportProd_iff hS _ Nat.prime_three).mpr ⟨by simp [S], h3_odd⟩)
  have h7_ev : Even (padicValRat 7 (alphaDual 29274 Q)) := by
    by_contra h7_odd
    exact h237_false 7 (by simp) ((prime_dvd_oddSupportProd_iff hS _ hp7).mpr ⟨by simp [S], h7_odd⟩)
  refine ⟨h2_ev, h3_ev, h7_ev, ?_⟩
  have hd_cases : d = 1 ∨ d = 17 ∨ d = 41 ∨ d = 17 * 41 := by
    have hd_dvd_717 : d ∣ 17 * 41 := by
      have h2nd : ¬ 2 ∣ d := fun h => h237_false 2 (by simp) h
      have h3nd : ¬ 3 ∣ d := fun h => h237_false 3 (by simp) h
      have h7nd : ¬ 7 ∣ d := fun h => h237_false 7 (by simp) h
      have hcop2 : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr h2nd
      have hcop3 : Nat.Coprime 3 d := Nat.prime_three.coprime_iff_not_dvd.mpr h3nd
      have hcop7 : Nat.Coprime 7 d := hp7.coprime_iff_not_dvd.mpr h7nd
      have h1 : d ∣ 3 * 7 * 17 * 41 := hcop2.symm.dvd_of_dvd_mul_left (by simpa [mul_assoc] using hd_dvd)
      have h2 : d ∣ 7 * 17 * 41 := hcop3.symm.dvd_of_dvd_mul_left (by simpa [mul_assoc] using h1)
      exact hcop7.symm.dvd_of_dvd_mul_left (by simpa [mul_assoc] using h2)
    by_cases h17 : 17 ∣ d <;> by_cases h41 : 41 ∣ d
    · have hd_ge : 17 * 41 ∣ d := (by decide : Nat.Coprime 17 41).mul_dvd_of_dvd_of_dvd h17 h41
      exact Or.inr (Or.inr (Or.inr (Nat.dvd_antisymm hd_dvd_717 hd_ge)))
    · have : d ∣ 17 := (hp41.coprime_iff_not_dvd.mpr h41).symm.dvd_of_dvd_mul_right hd_dvd_717
      rcases (Nat.dvd_prime hp17).mp this with h1 | h17'
      · rw [h1] at h17; exact absurd h17 (by decide)
      · exact Or.inr (Or.inl h17')
    · have : d ∣ 41 := (hp17.coprime_iff_not_dvd.mpr h17).symm.dvd_of_dvd_mul_left hd_dvd_717
      rcases (Nat.dvd_prime hp41).mp this with h1 | h41'
      · rw [h1] at h41; exact absurd h41 (by decide)
      · exact Or.inr (Or.inr (Or.inl h41'))
    · have hcop17 : Nat.Coprime 17 d := hp17.coprime_iff_not_dvd.mpr h17
      have : d ∣ 41 := hcop17.symm.dvd_of_dvd_mul_left hd_dvd_717
      have : d ∣ 1 := (hp41.coprime_iff_not_dvd.mpr h41).symm.dvd_of_dvd_mul_left this
      exact Or.inl (Nat.dvd_one.mp this)
  have hd_not17 : d ≠ 17 := by
    intro hd17
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (29274 : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      exact hnot_one 17 hp17 (by rw [hd17]) ha_eq
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq
        exact hnot_one 17 hp17 (by rw [hd17]) ha_eq
      · have ha_eq' : X = (17 : ℚ) * r ^ 2 := by
          have h1 : alphaDual 29274 (.some X Y hns) = (d : ℚ) * r ^ 2 := ha_eq
          rw [alphaDual_some_ne_zero hX] at h1
          exact h1.trans (by simp [d, hd17])
        have hcurve := (EnDual_equation_iff 29274 X Y).mp hns.1
        have hp17Z : Prime (17 : ℤ) := Nat.prime_iff_prime_int.mp hp17
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := 29274) (d := 17) (c := 201639312)
            (by norm_num) (by norm_num) (fun k hk => hp17Z.dvd_of_dvd_pow hk)
            hX hcurve hr0 ha_eq'
        exact no_primitive_sol_29274_dual_d17 hcop heq
  have hd_not41 : d ≠ 41 := by
    intro hd41
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (29274 : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      exact hnot_one 41 hp41 (by rw [hd41]) ha_eq
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq
        exact hnot_one 41 hp41 (by rw [hd41]) ha_eq
      · have ha_eq' : X = (41 : ℚ) * r ^ 2 := by
          have h1 : alphaDual 29274 (.some X Y hns) = (d : ℚ) * r ^ 2 := ha_eq
          rw [alphaDual_some_ne_zero hX] at h1
          exact h1.trans (by simp [d, hd41])
        have hcurve := (EnDual_equation_iff 29274 X Y).mp hns.1
        have hp41Z : Prime (41 : ℤ) := Nat.prime_iff_prime_int.mp hp41
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := 29274) (d := 41) (c := 83606544)
            (by norm_num) (by norm_num) (fun k hk => hp41Z.dvd_of_dvd_pow hk)
            hX hcurve hr0 ha_eq'
        exact no_primitive_sol_29274_dual_d41 hcop heq
  rcases hd_cases with hd1 | hd17 | hd41 | hd697
  · constructor <;> intro _
    · by_contra h41; have : 41 ∣ d := (prime_dvd_oddSupportProd_iff hS _ hp41).mpr ⟨by simp [S], h41⟩
      rw [hd1] at this; exact hp41.not_dvd_one this
    · by_contra h17; have : 17 ∣ d := (prime_dvd_oddSupportProd_iff hS _ hp17).mpr ⟨by simp [S], h17⟩
      rw [hd1] at this; exact hp17.not_dvd_one this
  · exact absurd hd17 hd_not17
  · exact absurd hd41 hd_not41
  · constructor <;> intro hE
    · exfalso
      have h17_dvd : 17 ∣ d := by rw [hd697]; exact dvd_mul_right 17 41
      exact ((prime_dvd_oddSupportProd_iff hS _ hp17).mp h17_dvd).2 hE
    · exfalso
      have h41_dvd : 41 ∣ d := by rw [hd697]; exact dvd_mul_left 41 17
      exact ((prime_dvd_oddSupportProd_iff hS _ hp41).mp h41_dvd).2 hE

private lemma card_range_alphaDualHom_29274_le_two :
    Nat.card (Set.range (alphaDualHom (by norm_num : (29274 : ℚ) ≠ 0))) ≤ 2 := by
  let hnQ : (29274 : ℚ) ≠ 0 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp41 : Nat.Prime 41 := by norm_num
  let u : Set.range (alphaDualHom hnQ) → ℚˣ :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose
  have hu : ∀ y, QuotientGroup.mk (u y) = y.1.toMul :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose_spec
  have hu_pos : ∀ y, 0 < (u y : ℚ) := by
    intro y
    obtain ⟨Q, hQ⟩ := y.2
    have hmk : (QuotientGroup.mk (u y) : SqClass) =
        QuotientGroup.mk (Units.mk0 (alphaDual (29274 : ℚ) Q) (alphaDual_ne_zero (29274 : ℚ) Q)) := by
      rw [hu y, ← hQ]; rfl
    obtain ⟨c, hc, hcu⟩ := quotient_mk_eq_iff_sqEquiv.mp hmk
    rw [Units.val_mk0] at hcu
    rw [hcu]
    exact mul_pos (alphaDual_pos (29274 : ℚ) hnQ Q) (sq_pos_of_ne_zero hc)
  let f : Set.range (alphaDualHom hnQ) → Multiplicative (ZMod 2) :=
    fun y => padicParity 17 (QuotientGroup.mk (u y))
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    let v : ℚˣ := (u y₁)⁻¹ * u y₂
    have hv_pos : 0 < (v : ℚ) := by
      rw [show (v : ℚ) = (u y₁ : ℚ)⁻¹ * (u y₂ : ℚ) by simp [v]]
      exact mul_pos (inv_pos.mpr (hu_pos y₁)) (hu_pos y₂)
    have hprop : ∀ y : Set.range (alphaDualHom hnQ),
        padicParity 2 (QuotientGroup.mk (u y)) = 1 ∧
        padicParity 3 (QuotientGroup.mk (u y)) = 1 ∧
        padicParity 7 (QuotientGroup.mk (u y)) = 1 ∧
        padicParity 41 (QuotientGroup.mk (u y)) = padicParity 17 (QuotientGroup.mk (u y)) := by
      intro y
      obtain ⟨Q, hQ⟩ := y.2
      have hmk : (QuotientGroup.mk (u y) : SqClass) =
          QuotientGroup.mk (Units.mk0 (alphaDual 29274 Q) (alphaDual_ne_zero 29274 Q)) := by
        rw [hu y, ← hQ]; rfl
      have hQprop := alphaDual_29274_even_237_and_17_iff_41 Q
      have hp_eq : ∀ q : ℕ, q.Prime →
          (padicParity q (QuotientGroup.mk (u y)) = 1 ↔ Even (padicValRat q (alphaDual 29274 Q))) := by
        intro q hq
        rw [hmk, padicParity_mk_eq_one_iff hq, Units.val_mk0]
      refine ⟨(hp_eq 2 Nat.prime_two).mpr hQprop.1, (hp_eq 3 Nat.prime_three).mpr hQprop.2.1,
        (hp_eq 7 hp7).mpr hQprop.2.2.1, ?_⟩
      have hiff : padicParity 41 (QuotientGroup.mk (u y)) = 1 ↔
          padicParity 17 (QuotientGroup.mk (u y)) = 1 := by
        rw [hp_eq 41 hp41, hp_eq 17 hp17]
        exact hQprop.2.2.2.symm
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (padicParity 41 (QuotientGroup.mk (u y))).toAdd with ha0 | ha1 <;>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (padicParity 17 (QuotientGroup.mk (u y))).toAdd with hb0 | hb1
      · rw [← ofAdd_toAdd (padicParity 41 _), ← ofAdd_toAdd (padicParity 17 _), ha0, hb0]
      · exfalso
        have ha' : padicParity 41 (QuotientGroup.mk (u y)) = 1 := by
          rw [← ofAdd_toAdd (padicParity 41 _), ha0]; rfl
        have hb' := hiff.mp ha'
        have hb0' : (padicParity 17 (QuotientGroup.mk (u y))).toAdd = 0 := by rw [hb']; rfl
        rw [hb1] at hb0'; exact (by decide : (1 : ZMod 2) ≠ 0) hb0'
      · exfalso
        have hb' : padicParity 17 (QuotientGroup.mk (u y)) = 1 := by
          rw [← ofAdd_toAdd (padicParity 17 _), hb0]; rfl
        have ha' := hiff.mpr hb'
        have ha0' : (padicParity 41 (QuotientGroup.mk (u y))).toAdd = 0 := by rw [ha']; rfl
        rw [ha1] at ha0'; exact (by decide : (1 : ZMod 2) ≠ 0) ha0'
      · rw [← ofAdd_toAdd (padicParity 41 _), ← ofAdd_toAdd (padicParity 17 _), ha1, hb1]
    have hv_even : ∀ p : ℕ, p.Prime → Even (padicValRat p (v : ℚ)) := by
      intro p hp
      rw [← padicParity_mk_eq_one_iff hp]
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          map_mul, map_inv]
      by_cases hp2 : p = 2
      · subst hp2; rw [(hprop y₁).1, (hprop y₂).1, inv_one, one_mul]
      · by_cases hp3 : p = 3
        · subst hp3; rw [(hprop y₁).2.1, (hprop y₂).2.1, inv_one, one_mul]
        · by_cases hp7ne : p = 7
          · subst hp7ne; rw [(hprop y₁).2.2.1, (hprop y₂).2.2.1, inv_one, one_mul]
          · by_cases hp17ne : p = 17
            · subst hp17ne; rw [show padicParity 17 (QuotientGroup.mk (u y₁)) = f y₁ from rfl,
                show padicParity 17 (QuotientGroup.mk (u y₂)) = f y₂ from rfl, h, inv_mul_cancel]
            · by_cases hp41ne : p = 41
              · subst hp41ne; rw [(hprop y₁).2.2.2, (hprop y₂).2.2.2,
                  show padicParity 17 (QuotientGroup.mk (u y₁)) = f y₁ from rfl,
                  show padicParity 17 (QuotientGroup.mk (u y₂)) = f y₂ from rfl, h, inv_mul_cancel]
              · obtain ⟨Q₁, hQ₁⟩ := y₁.2
                obtain ⟨Q₂, hQ₂⟩ := y₂.2
                have hpS : p ∉ supportPrimes 29274 := by
                  intro hmem
                  rw [supportPrimes, Nat.mem_primeFactors] at hmem
                  have hdvd : p ∣ 2 ^ 2 * 3 * 7 * 17 * 41 := by simpa using hmem.2.1
                  rcases hp.dvd_mul.mp hdvd with h23717 | h41d
                  · rcases hp.dvd_mul.mp h23717 with h237 | h17d
                    · rcases hp.dvd_mul.mp h237 with h23 | h7d
                      · rcases hp.dvd_mul.mp h23 with h2d | h3d
                        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2d))
                        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3d)
                      · exact hp7ne ((Nat.prime_dvd_prime_iff_eq hp hp7).mp h7d)
                    · exact hp17ne ((Nat.prime_dvd_prime_iff_eq hp hp17).mp h17d)
                  · exact hp41ne ((Nat.prime_dvd_prime_iff_eq hp hp41).mp h41d)
                have hq₁ : QuotientGroup.mk (u y₁) ∈ Q_S_2 (supportPrimes 29274) := by
                  rw [hu y₁, ← hQ₁]; exact alphaDualHom_mem_Q_S_2 (by norm_num) Q₁
                have hq₂ : QuotientGroup.mk (u y₂) ∈ Q_S_2 (supportPrimes 29274) := by
                  rw [hu y₂, ← hQ₂]; exact alphaDualHom_mem_Q_S_2 (by norm_num) Q₂
                rw [hq₁ p hp hpS, hq₂ p hp hpS, inv_one, one_mul]
    have hv1 : QuotientGroup.mk v = (1 : SqClass) := sqClass_eq_one_of_pos_even' hv_pos hv_even
    have heq : (QuotientGroup.mk (u y₁) : SqClass) = QuotientGroup.mk (u y₂) := by
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hv1
      exact inv_mul_eq_one.mp hv1
    exact Subtype.ext (Additive.toMul.injective (by rw [← hu y₁, ← hu y₂, heq]))
  have hle := Nat.card_le_card_of_injective f hf
  have hcardM : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card 2)
  exact hle.trans_eq hcardM

private lemma alpha_29274_not_d17 (P : (En (29274 : ℚ)).toAffine.Point)
    (hpos : 0 < alpha 29274 P)
    (h2 : Even (padicValRat 2 (alpha 29274 P)))
    (h3 : Even (padicValRat 3 (alpha 29274 P)))
    (h7 : Even (padicValRat 7 (alpha 29274 P)))
    (h17 : ¬ Even (padicValRat 17 (alpha 29274 P)))
    (h41 : Even (padicValRat 41 (alpha 29274 P))) : False := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp41 : Nat.Prime 41 := by norm_num
  have hp17Z : Prime (17 : ℤ) := Nat.prime_iff_prime_int.mp hp17
  have hv17_self : padicValRat 17 (17 : ℚ) = 1 := by simpa using padicValRat_prime_self' hp17
  let u : ℚˣ := Units.mk0 ((17 : ℚ)⁻¹ * alpha 29274 P)
    (mul_ne_zero (inv_ne_zero (by norm_num)) (alpha_ne_zero 29274 P))
  have hu_pos : 0 < (u : ℚ) := mul_pos (inv_pos.mpr (by norm_num)) hpos
  have hu_all : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ)) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    change Even (padicValRat p ((17 : ℚ)⁻¹ * alpha 29274 P))
    rw [padicValRat.mul (inv_ne_zero (by norm_num)) (alpha_ne_zero 29274 P), padicValRat.inv]
    by_cases hp17ne : p = 17
    · subst hp17ne
      rw [hv17_self]
      rw [Int.not_even_iff_odd] at h17
      obtain ⟨k, hk⟩ := h17
      exact ⟨k, by omega⟩
    · have hv17 : padicValRat p (17 : ℚ) = 0 :=
        padicValRat_int_zero_of_not_dvd' hp fun hd =>
          hp17ne ((Nat.prime_dvd_prime_iff_eq hp hp17).mp (Int.natCast_dvd.mp hd))
      rw [hv17, neg_zero, zero_add]
      by_cases hp2 : p = 2
      · subst hp2; exact h2
      · by_cases hp3 : p = 3
        · subst hp3; exact h3
        · by_cases hp7ne : p = 7
          · subst hp7ne; exact h7
          · by_cases hp41ne : p = 41
            · subst hp41ne; exact h41
            · have hp_ndvd : ¬ (p : ℤ) ∣ 29274 := by
                intro hd
                have hdN : p ∣ 2 * 3 * 7 * 17 * 41 := by simpa using Int.natCast_dvd.mp hd
                rcases hp.dvd_mul.mp hdN with h23717 | h41d
                · rcases hp.dvd_mul.mp h23717 with h237 | h17d
                  · rcases hp.dvd_mul.mp h237 with h23 | h7d
                    · rcases hp.dvd_mul.mp h23 with h2d | h3d
                      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)
                      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3d)
                    · exact hp7ne ((Nat.prime_dvd_prime_iff_eq hp hp7).mp h7d)
                  · exact hp17ne ((Nat.prime_dvd_prime_iff_eq hp hp17).mp h17d)
                · exact hp41ne ((Nat.prime_dvd_prime_iff_eq hp hp41).mp h41d)
              rcases P with _ | ⟨x, y, hns⟩
              · rw [show (Affine.Point.zero : (En (29274 : ℚ)).toAffine.Point) = 0 from rfl,
                    alpha_zero]; simp
              · by_cases hx : x = 0
                · subst hx; rw [alpha_some_zero]; simp
                · rw [alpha_some_ne_zero hx]
                  exact even_padicValRat_of_En_not_dvd (by norm_num) hp hp_ndvd hx
                    ((En_equation_iff 29274 x y).mp hns.1)
  obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hu_pos.le, hu_all⟩
  have hr0 : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact u.ne_zero hr
  have ha_eq : alpha 29274 P = 17 * r ^ 2 := by
    have hu_eq : (17 : ℚ)⁻¹ * alpha 29274 P = r * r := hr; linarith
  have hnot17 : ∀ r0 : ℚ, r0 ≠ 0 → 1 = 17 * r0 ^ 2 → False := by
    intro r0 hr0_ne heq_1
    have hlt := congrArg (padicValRat 17) heq_1.symm
    have : Fact (Nat.Prime 17) := ⟨hp17⟩
    rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hr0_ne), hv17_self,
        padicValRat.pow, padicValRat.one] at hlt
    push_cast at hlt; omega
  have hnot_neg1 : ∀ r0 : ℚ, r0 ≠ 0 → -1 = 17 * r0 ^ 2 → False := by
    intro r0 _ heq_1
    have : 0 < 17 * r0 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero ‹_›)
    linarith
  rcases P with _ | ⟨x, y, hns⟩
  · rw [show (Affine.Point.zero : (En (29274 : ℚ)).toAffine.Point) = 0 from rfl, alpha_zero] at ha_eq
    exact hnot17 r hr0 ha_eq
  · by_cases hx : x = 0
    · subst hx; rw [alpha_some_zero] at ha_eq; exact hnot_neg1 r hr0 ha_eq
    · rw [alpha_some_ne_zero hx] at ha_eq
      obtain ⟨W, U, V, hcop, heq⟩ :=
        primary_sqClass_int_equation (n := 29274) (d := 17) (c := -50409828)
          (by norm_num) (by norm_num) (fun k hk => hp17Z.dvd_of_dvd_pow hk)
          hx ((En_equation_iff 29274 x y).mp hns.1) hr0 ha_eq
      exact no_primitive_sol_29274_primary_d17 hcop heq

private lemma card_range_alphaHom_29274_le_63 :
    Nat.card (Set.range (alphaHom (by norm_num : (29274 : ℚ) ≠ 0))) ≤ 63 := by
  let hnQ : (29274 : ℚ) ≠ 0 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp41 : Nat.Prime 41 := by norm_num
  let u : Set.range (alphaHom hnQ) → ℚˣ :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose
  have hu : ∀ y, QuotientGroup.mk (u y) = y.1.toMul :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose_spec
  let A := Bool × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let target : A := (true, 1, 1, 1, Multiplicative.ofAdd 1, 1)
  let T := { z : A // z ≠ target }
  have hne : ∀ y : Set.range (alphaHom hnQ),
      ((decide (0 < (u y : ℚ)), padicParity 2 (QuotientGroup.mk (u y)),
        padicParity 3 (QuotientGroup.mk (u y)), padicParity 7 (QuotientGroup.mk (u y)),
        padicParity 17 (QuotientGroup.mk (u y)), padicParity 41 (QuotientGroup.mk (u y))) : A) ≠
        target := by
    intro y heq
    obtain ⟨P, hP⟩ := y.2
    have hmk : (QuotientGroup.mk (u y) : SqClass) =
        QuotientGroup.mk (Units.mk0 (alpha 29274 P) (alpha_ne_zero 29274 P)) := by
      rw [hu y, ← hP]; rfl
    have hsgn : decide (0 < (u y : ℚ)) = true := congrArg Prod.fst heq
    have hpos_u : 0 < (u y : ℚ) := by simpa using hsgn
    obtain ⟨c, hc, hcu⟩ := quotient_mk_eq_iff_sqEquiv.mp hmk
    rw [Units.val_mk0] at hcu
    have hpos : 0 < alpha 29274 P := by
      have : 0 < alpha 29274 P * c ^ 2 := hcu ▸ hpos_u
      exact (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hc)).mp this
    have hp_val : ∀ q : ℕ, q.Prime →
        padicParity q (QuotientGroup.mk (Units.mk0 (alpha 29274 P) (alpha_ne_zero 29274 P))) =
          padicParity q (QuotientGroup.mk (u y)) := fun q _ => congrArg (padicParity q) hmk.symm
    have h2 : Even (padicValRat 2 (alpha 29274 P)) := by
      rw [← Units.val_mk0 (alpha_ne_zero 29274 P), ← padicParity_mk_eq_one_iff Nat.prime_two,
          hp_val 2 Nat.prime_two]
      exact congrArg (fun z => z.2.1) heq
    have h3 : Even (padicValRat 3 (alpha 29274 P)) := by
      rw [← Units.val_mk0 (alpha_ne_zero 29274 P), ← padicParity_mk_eq_one_iff Nat.prime_three,
          hp_val 3 Nat.prime_three]
      exact congrArg (fun z => z.2.2.1) heq
    have h7 : Even (padicValRat 7 (alpha 29274 P)) := by
      rw [← Units.val_mk0 (alpha_ne_zero 29274 P), ← padicParity_mk_eq_one_iff hp7,
          hp_val 7 hp7]
      exact congrArg (fun z => z.2.2.2.1) heq
    have h17_not : ¬ Even (padicValRat 17 (alpha 29274 P)) := by
      intro hev
      rw [← Units.val_mk0 (alpha_ne_zero 29274 P), ← padicParity_mk_eq_one_iff hp17,
          hp_val 17 hp17] at hev
      have h17eq : padicParity 17 (QuotientGroup.mk (u y)) = Multiplicative.ofAdd 1 :=
        congrArg (fun z => z.2.2.2.2.1) heq
      rw [h17eq] at hev
      exact (by decide : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1) hev
    have h41 : Even (padicValRat 41 (alpha 29274 P)) := by
      rw [← Units.val_mk0 (alpha_ne_zero 29274 P), ← padicParity_mk_eq_one_iff hp41,
          hp_val 41 hp41]
      exact congrArg (fun z => z.2.2.2.2.2) heq
    exact alpha_29274_not_d17 P hpos h2 h3 h7 h17_not h41
  let f : Set.range (alphaHom hnQ) → T := fun y =>
    ⟨(decide (0 < (u y : ℚ)), padicParity 2 (QuotientGroup.mk (u y)),
      padicParity 3 (QuotientGroup.mk (u y)), padicParity 7 (QuotientGroup.mk (u y)),
      padicParity 17 (QuotientGroup.mk (u y)), padicParity 41 (QuotientGroup.mk (u y))), hne y⟩
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    have hv_eq := congrArg Subtype.val h
    have hsgn : decide (0 < (u y₁ : ℚ)) = decide (0 < (u y₂ : ℚ)) := congrArg Prod.fst hv_eq
    have hp2_eq : padicParity 2 (QuotientGroup.mk (u y₁)) =
        padicParity 2 (QuotientGroup.mk (u y₂)) := congrArg (fun z => z.2.1) hv_eq
    have hp3_eq : padicParity 3 (QuotientGroup.mk (u y₁)) =
        padicParity 3 (QuotientGroup.mk (u y₂)) := congrArg (fun z => z.2.2.1) hv_eq
    have hp7_eq : padicParity 7 (QuotientGroup.mk (u y₁)) =
        padicParity 7 (QuotientGroup.mk (u y₂)) := congrArg (fun z => z.2.2.2.1) hv_eq
    have hp17_eq : padicParity 17 (QuotientGroup.mk (u y₁)) =
        padicParity 17 (QuotientGroup.mk (u y₂)) := congrArg (fun z => z.2.2.2.2.1) hv_eq
    have hp41_eq : padicParity 41 (QuotientGroup.mk (u y₁)) =
        padicParity 41 (QuotientGroup.mk (u y₂)) := congrArg (fun z => z.2.2.2.2.2) hv_eq
    let v : ℚˣ := (u y₁)⁻¹ * u y₂
    have hv_pos : 0 < (v : ℚ) := by
      rw [show (v : ℚ) = (u y₁ : ℚ)⁻¹ * (u y₂ : ℚ) by simp [v]]
      by_cases h1 : 0 < (u y₁ : ℚ)
      · have h2 : 0 < (u y₂ : ℚ) := by have hs' := hsgn; simp [h1] at hs'; exact hs'
        exact mul_pos (inv_pos.mpr h1) h2
      · have h1' : (u y₁ : ℚ) < 0 := lt_of_le_of_ne (not_lt.mp h1) (u y₁).ne_zero
        have h2 : ¬ 0 < (u y₂ : ℚ) := by have hs' := hsgn; simp [h1] at hs'; exact not_lt.mpr hs'
        have h2' : (u y₂ : ℚ) < 0 := lt_of_le_of_ne (not_lt.mp h2) (u y₂).ne_zero
        exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr h1') h2'
    have hv_even : ∀ p : ℕ, p.Prime → Even (padicValRat p (v : ℚ)) := by
      intro p hp
      rw [← padicParity_mk_eq_one_iff hp]
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          map_mul, map_inv]
      by_cases hp2 : p = 2
      · subst hp2; rw [hp2_eq, inv_mul_cancel]
      · by_cases hp3 : p = 3
        · subst hp3; rw [hp3_eq, inv_mul_cancel]
        · by_cases hp7ne : p = 7
          · subst hp7ne; rw [hp7_eq, inv_mul_cancel]
          · by_cases hp17ne : p = 17
            · subst hp17ne; rw [hp17_eq, inv_mul_cancel]
            · by_cases hp41ne : p = 41
              · subst hp41ne; rw [hp41_eq, inv_mul_cancel]
              · obtain ⟨P₁, hP₁⟩ := y₁.2
                obtain ⟨P₂, hP₂⟩ := y₂.2
                have hpS : p ∉ supportPrimes 29274 := by
                  intro hmem
                  rw [supportPrimes, Nat.mem_primeFactors] at hmem
                  have hdvd : p ∣ 2 ^ 2 * 3 * 7 * 17 * 41 := by simpa using hmem.2.1
                  rcases hp.dvd_mul.mp hdvd with h23717 | h41d
                  · rcases hp.dvd_mul.mp h23717 with h237 | h17d
                    · rcases hp.dvd_mul.mp h237 with h23 | h7d
                      · rcases hp.dvd_mul.mp h23 with h2d | h3d
                        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2d))
                        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3d)
                      · exact hp7ne ((Nat.prime_dvd_prime_iff_eq hp hp7).mp h7d)
                    · exact hp17ne ((Nat.prime_dvd_prime_iff_eq hp hp17).mp h17d)
                  · exact hp41ne ((Nat.prime_dvd_prime_iff_eq hp hp41).mp h41d)
                have hq₁ : QuotientGroup.mk (u y₁) ∈ Q_S_2 (supportPrimes 29274) := by
                  rw [hu y₁, ← hP₁]; exact alphaHom_mem_Q_S_2 (by norm_num) P₁
                have hq₂ : QuotientGroup.mk (u y₂) ∈ Q_S_2 (supportPrimes 29274) := by
                  rw [hu y₂, ← hP₂]; exact alphaHom_mem_Q_S_2 (by norm_num) P₂
                rw [hq₁ p hp hpS, hq₂ p hp hpS, inv_one, one_mul]
    have hv1 : QuotientGroup.mk v = (1 : SqClass) := sqClass_eq_one_of_pos_even' hv_pos hv_even
    have heq : (QuotientGroup.mk (u y₁) : SqClass) = QuotientGroup.mk (u y₂) := by
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hv1
      exact inv_mul_eq_one.mp hv1
    exact Subtype.ext (Additive.toMul.injective (by rw [← hu y₁, ← hu y₂, heq]))
  have hle := Nat.card_le_card_of_injective f hf
  have hcardM : Fintype.card (Multiplicative (ZMod 2)) = 2 :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card 2)
  have hcardA : Fintype.card A = 64 := by
    simp only [A, Fintype.card_prod, Fintype.card_bool, hcardM]
  have hcardT : Nat.card T = 63 := by
    classical
    dsimp only [T]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hcardA]
    simp
  exact hle.trans_eq hcardT

/-- **Exact Mordell-Weil rank of `E_29274 : y^2 = x^3 - 29274^2 x` is `4`**. -/
theorem mwRank_29274_eq_four : mwRank 29274 = 4 := by
  have hbound : 4 * 2 ^ mwRank 29274 ≤ 126 := by
    calc 4 * 2 ^ mwRank 29274
        ≤ Nat.card (Set.range (alphaHom (by norm_num : (29274 : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by norm_num : (29274 : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le 29274 (by norm_num)
      _ ≤ 63 * 2 := Nat.mul_le_mul card_range_alphaHom_29274_le_63 card_range_alphaDualHom_29274_le_two
      _ = 126 := by norm_num
  have hle : mwRank 29274 ≤ 4 := by
    by_contra hgt
    have hge5 : 5 ≤ mwRank 29274 := by omega
    have h32 : 32 ≤ 2 ^ mwRank 29274 := by
      calc (32 : ℕ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ mwRank 29274 := Nat.pow_le_pow_right (by norm_num) hge5
    omega
  exact Nat.le_antisymm hle mwRank_29274_ge_four

end RankFourUpperBound

end Bsd389a1
