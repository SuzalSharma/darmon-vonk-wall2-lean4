import Bsd389a1.CongruentNumberEquivalence
import Bsd389a1.MordellWeilRank
import Bsd389a1.RegulatorPositivity

/-!
# Mordell-Weil Rank >= 3 and Regulator Positivity for `E_1254`

Formalizes the congruent number curve `E_1254 : y^2 = x^3 - 1254^2 x` with three rational points:
- `E1254_P1 = (-1058, 21896)`
- `E1254_P2 = (-912, 25992)`
- `E1254_P3 = (-528, 26136)`

Using the 2-descent map `alphaHom` alone, every nontrivial binary linear combination of
`E1254_P1, E1254_P2, E1254_P3` is separated from all four 2-torsion points of `E_1254(ℚ)`, proving:
- `E1254_rank_ge_three : LinearIndependent ℤ ![E1254_P1, E1254_P2, E1254_P3]`
- `mwRank_1254_ge_three : 3 ≤ mwRank 1254`
- `E1254_regulator_pos : 0 < bsdRegulator 1254 ![E1254_P1, E1254_P2, E1254_P3]`
- `isCongruentNumber_1254 : IsCongruentNumber 1254`
-/

namespace Bsd389a1

open WeierstrassCurve

noncomputable def E1254_P1 : (En (1254 : ℚ)).toAffine.Point :=
  .some (-1058) 21896 (En_nonsingular_of_eq (by norm_num) (by norm_num))

noncomputable def E1254_P2 : (En (1254 : ℚ)).toAffine.Point :=
  .some (-912) 25992 (En_nonsingular_of_eq (by norm_num) (by norm_num))

noncomputable def E1254_P3 : (En (1254 : ℚ)).toAffine.Point :=
  .some (-528) 26136 (En_nonsingular_of_eq (by norm_num) (by norm_num))

private lemma sqEquiv_symm' {a b : ℚ} (h : SqEquiv a b) : SqEquiv b a := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero hc, by field_simp [hc]⟩

private lemma alphaHom_ne_of_not_sqEquiv {n : ℚ} (hn : n ≠ 0)
    (P T : (En n).toAffine.Point) (h : ¬ SqEquiv (alpha n P) (alpha n T)) :
    alphaHom hn P ≠ alphaHom hn T := by
  intro heq
  exact h ((alphaHom_eq_iff hn P T).mp heq)

private lemma alphaHom_add_ne_of_not_sqEquiv {n : ℚ} (hn : n ≠ 0)
    (P Q T : (En n).toAffine.Point) (h : ¬ SqEquiv (alpha n P * alpha n Q) (alpha n T)) :
    alphaHom hn (P + Q) ≠ alphaHom hn T := by
  intro heq
  have hsq := (alphaHom_eq_iff hn (P + Q) T).mp heq
  exact h ((sqEquiv_symm' (alpha_add_sq_equiv hn P Q)).trans hsq)

private lemma alphaHom_add3_ne_of_not_sqEquiv {n : ℚ} (hn : n ≠ 0)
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
  exact h ((sqEquiv_symm' htot).trans hsq)

private lemma not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    {p : ℕ} (hp : p.Prime) (r c : ℤ) (hndvd : ¬ (p : ℤ) ∣ r) (hc : c ≠ 0)
    (heq : a * b = (p : ℚ) * (r : ℚ) * (c : ℚ) ^ 2) : ¬ SqEquiv a b := by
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
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hpQ0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hvp_pr : padicValRat p ((p : ℚ) * (r : ℚ) * (c : ℚ) ^ 2) = 1 + 2 * padicValRat p (c : ℚ) := by
    rw [padicValRat.mul (mul_ne_zero hpQ0 hr0) (pow_ne_zero 2 hc0),
        padicValRat.mul hpQ0 hr0, padicValRat.pow]
    have hvp_p : padicValRat p (p : ℚ) = 1 := by
      rw [show (p : ℚ) = ((p : ℕ) : ℚ) from rfl, padicValRat.of_nat]
      exact_mod_cast padicValNat.self hp.one_lt
    have hvp_r : padicValRat p (r : ℚ) = 0 := by
      rw [padicValRat.of_int_multiplicity, multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero]
    rw [hvp_p, hvp_r, add_zero]
    push_cast; ring
  rw [heq, hvp_pr] at hvp_even
  omega

private lemma E1254_alpha_P1 : alpha (1254 : ℚ) E1254_P1 = -1058 := by
  simpa [E1254_P1] using alpha_some_ne_zero (n := (1254 : ℚ)) (y := 21896)
    (h := En_nonsingular_of_eq (by norm_num) (by norm_num)) (by norm_num)

private lemma E1254_alpha_P2 : alpha (1254 : ℚ) E1254_P2 = -912 := by
  simpa [E1254_P2] using alpha_some_ne_zero (n := (1254 : ℚ)) (y := 25992)
    (h := En_nonsingular_of_eq (by norm_num) (by norm_num)) (by norm_num)

private lemma E1254_alpha_P3 : alpha (1254 : ℚ) E1254_P3 = -528 := by
  simpa [E1254_P3] using alpha_some_ne_zero (n := (1254 : ℚ)) (y := 26136)
    (h := En_nonsingular_of_eq (by norm_num) (by norm_num)) (by norm_num)

/-- The three points `E1254_P1, E1254_P2, E1254_P3` on `E_1254(ℚ)` are `ℤ`-linearly independent. -/
theorem E1254_rank_ge_three : LinearIndependent ℤ ![E1254_P1, E1254_P2, E1254_P3] := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp11 : Nat.Prime 11 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hn : (0 : ℤ) < 1254 := by norm_num
  refine linearIndependent_of_deltaHom_descent hn ![E1254_P1, E1254_P2, E1254_P3] ?_
  intro e he he0
  dsimp only
  let hnQ : (1254 : ℚ) ≠ 0 := by norm_num
  let T0 : (En (1254 : ℚ)).toAffine.Point := .some 0 0 (En_nonsingular_of_eq hnQ (by ring))
  let T1 : (En (1254 : ℚ)).toAffine.Point := .some 1254 0 (En_nonsingular_of_eq hnQ (by ring))
  let T2 : (En (1254 : ℚ)).toAffine.Point := .some (-1254) 0 (En_nonsingular_of_eq hnQ (by ring))
  have ha_0 : alpha (1254 : ℚ) 0 = 1 := alpha_zero 1254
  have ha_T0 : alpha (1254 : ℚ) T0 = -1 := by
    simpa [T0] using alpha_some_zero (1254 : ℚ) 0 (En_nonsingular_of_eq hnQ (by ring))
  have ha_T1 : alpha (1254 : ℚ) T1 = 1254 := by
    simpa [T1] using alpha_some_ne_zero (n := (1254 : ℚ)) (x := 1254) (y := 0)
      (by norm_num) (En_nonsingular_of_eq hnQ (by ring))
  have ha_T2 : alpha (1254 : ℚ) T2 = -1254 := by
    simpa [T2] using alpha_some_ne_zero (n := (1254 : ℚ)) (x := -1254) (y := 0)
      (by norm_num) (En_nonsingular_of_eq hnQ (by ring))
  have halpha_sep : ∀ Q : (En (1254 : ℚ)).toAffine.Point,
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
  have hsum : (∑ i : Fin 3, e i • (![E1254_P1, E1254_P2, E1254_P3] : Fin 3 → _) i) =
      e 0 • E1254_P1 + e 1 • E1254_P2 + e 2 • E1254_P3 := by
    simp [Fin.sum_univ_three, add_assoc]
  rw [hsum]
  rcases he 0 with h0 | h0 <;> rcases he 1 with h1 | h1 <;> rcases he 2 with h2 | h2
  · exfalso; apply he0; ext i; fin_cases i <;> assumption
  · simp only [h0, h1, h2, zero_zsmul, one_zsmul, zero_add]
    refine halpha_sep E1254_P3 ?_ ?_ ?_ ?_
    · refine alphaHom_ne_of_not_sqEquiv hnQ E1254_P3 0 ?_
      rw [ha_0, E1254_alpha_P3]
      exact not_sqEquiv_of_neg_pos (by norm_num) one_pos
    · refine alphaHom_ne_of_not_sqEquiv hnQ E1254_P3 T0 ?_
      rw [ha_T0, E1254_alpha_P3]
      exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq (by norm_num) (by norm_num)
        hp3 176 1 (by decide) (by norm_num) (by norm_num)
    · refine alphaHom_ne_of_not_sqEquiv hnQ E1254_P3 T1 ?_
      rw [ha_T1, E1254_alpha_P3]
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num)
    · refine alphaHom_ne_of_not_sqEquiv hnQ E1254_P3 T2 ?_
      rw [ha_T2, E1254_alpha_P3]
      exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq (by norm_num) (by norm_num)
        hp19 34848 1 (by decide) (by norm_num) (by norm_num)
  · simp only [h0, h1, h2, zero_zsmul, one_zsmul, zero_add, add_zero]
    refine halpha_sep E1254_P2 ?_ ?_ ?_ ?_
    · refine alphaHom_ne_of_not_sqEquiv hnQ E1254_P2 0 ?_
      rw [ha_0, E1254_alpha_P2]
      exact not_sqEquiv_of_neg_pos (by norm_num) one_pos
    · refine alphaHom_ne_of_not_sqEquiv hnQ E1254_P2 T0 ?_
      rw [ha_T0, E1254_alpha_P2]
      exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq (by norm_num) (by norm_num)
        hp3 304 1 (by decide) (by norm_num) (by norm_num)
    · refine alphaHom_ne_of_not_sqEquiv hnQ E1254_P2 T1 ?_
      rw [ha_T1, E1254_alpha_P2]
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num)
    · refine alphaHom_ne_of_not_sqEquiv hnQ E1254_P2 T2 ?_
      rw [ha_T2, E1254_alpha_P2]
      exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq (by norm_num) (by norm_num)
        hp11 103968 1 (by decide) (by norm_num) (by norm_num)
  · simp only [h0, h1, h2, zero_zsmul, one_zsmul, zero_add]
    refine halpha_sep (E1254_P2 + E1254_P3) ?_ ?_ ?_ ?_
    · refine alphaHom_add_ne_of_not_sqEquiv hnQ E1254_P2 E1254_P3 0 ?_
      rw [ha_0, E1254_alpha_P2, E1254_alpha_P3]
      exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq (by norm_num) (by norm_num)
        hp11 43776 1 (by decide) (by norm_num) (by norm_num)
    · refine alphaHom_add_ne_of_not_sqEquiv hnQ E1254_P2 E1254_P3 T0 ?_
      intro h
      rw [ha_T0, E1254_alpha_P2, E1254_alpha_P3] at h
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm' h)
    · refine alphaHom_add_ne_of_not_sqEquiv hnQ E1254_P2 E1254_P3 T1 ?_
      rw [ha_T1, E1254_alpha_P2, E1254_alpha_P3]
      exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq (by norm_num) (by norm_num)
        hp2 3 10032 (by decide) (by norm_num) (by norm_num)
    · refine alphaHom_add_ne_of_not_sqEquiv hnQ E1254_P2 E1254_P3 T2 ?_
      intro h
      rw [ha_T2, E1254_alpha_P2, E1254_alpha_P3] at h
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm' h)
  · simp only [h0, h1, h2, zero_zsmul, one_zsmul, add_zero]
    refine halpha_sep E1254_P1 ?_ ?_ ?_ ?_
    · refine alphaHom_ne_of_not_sqEquiv hnQ E1254_P1 0 ?_
      rw [ha_0, E1254_alpha_P1]
      exact not_sqEquiv_of_neg_pos (by norm_num) one_pos
    · refine alphaHom_ne_of_not_sqEquiv hnQ E1254_P1 T0 ?_
      rw [ha_T0, E1254_alpha_P1]
      exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq (by norm_num) (by norm_num)
        hp2 1 23 (by decide) (by norm_num) (by norm_num)
    · refine alphaHom_ne_of_not_sqEquiv hnQ E1254_P1 T1 ?_
      rw [ha_T1, E1254_alpha_P1]
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num)
    · refine alphaHom_ne_of_not_sqEquiv hnQ E1254_P1 T2 ?_
      rw [ha_T2, E1254_alpha_P1]
      exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq (by norm_num) (by norm_num)
        hp3 442244 1 (by decide) (by norm_num) (by norm_num)
  · simp only [h0, h1, h2, zero_zsmul, one_zsmul, add_zero]
    refine halpha_sep (E1254_P1 + E1254_P3) ?_ ?_ ?_ ?_
    · refine alphaHom_add_ne_of_not_sqEquiv hnQ E1254_P1 E1254_P3 0 ?_
      rw [ha_0, E1254_alpha_P1, E1254_alpha_P3]
      exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq (by norm_num) (by norm_num)
        hp3 186208 1 (by decide) (by norm_num) (by norm_num)
    · refine alphaHom_add_ne_of_not_sqEquiv hnQ E1254_P1 E1254_P3 T0 ?_
      intro h
      rw [ha_T0, E1254_alpha_P1, E1254_alpha_P3] at h
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm' h)
    · refine alphaHom_add_ne_of_not_sqEquiv hnQ E1254_P1 E1254_P3 T1 ?_
      rw [ha_T1, E1254_alpha_P1, E1254_alpha_P3]
      exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq (by norm_num) (by norm_num)
        hp19 36869184 1 (by decide) (by norm_num) (by norm_num)
    · refine alphaHom_add_ne_of_not_sqEquiv hnQ E1254_P1 E1254_P3 T2 ?_
      intro h
      rw [ha_T2, E1254_alpha_P1, E1254_alpha_P3] at h
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm' h)
  · simp only [h0, h1, h2, zero_zsmul, one_zsmul, add_zero]
    refine halpha_sep (E1254_P1 + E1254_P2) ?_ ?_ ?_ ?_
    · refine alphaHom_add_ne_of_not_sqEquiv hnQ E1254_P1 E1254_P2 0 ?_
      rw [ha_0, E1254_alpha_P1, E1254_alpha_P2]
      exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq (by norm_num) (by norm_num)
        hp3 321632 1 (by decide) (by norm_num) (by norm_num)
    · refine alphaHom_add_ne_of_not_sqEquiv hnQ E1254_P1 E1254_P2 T0 ?_
      intro h
      rw [ha_T0, E1254_alpha_P1, E1254_alpha_P2] at h
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm' h)
    · refine alphaHom_add_ne_of_not_sqEquiv hnQ E1254_P1 E1254_P2 T1 ?_
      rw [ha_T1, E1254_alpha_P1, E1254_alpha_P2]
      exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq (by norm_num) (by norm_num)
        hp11 109998144 1 (by decide) (by norm_num) (by norm_num)
    · refine alphaHom_add_ne_of_not_sqEquiv hnQ E1254_P1 E1254_P2 T2 ?_
      intro h
      rw [ha_T2, E1254_alpha_P1, E1254_alpha_P2] at h
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm' h)
  · simp only [h0, h1, h2, one_zsmul]
    refine halpha_sep (E1254_P1 + E1254_P2 + E1254_P3) ?_ ?_ ?_ ?_
    · refine alphaHom_add3_ne_of_not_sqEquiv hnQ E1254_P1 E1254_P2 E1254_P3 0 ?_
      rw [ha_0, E1254_alpha_P1, E1254_alpha_P2, E1254_alpha_P3]
      exact not_sqEquiv_of_neg_pos (by norm_num) one_pos
    · refine alphaHom_add3_ne_of_not_sqEquiv hnQ E1254_P1 E1254_P2 E1254_P3 T0 ?_
      rw [ha_T0, E1254_alpha_P1, E1254_alpha_P2, E1254_alpha_P3]
      exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq (by norm_num) (by norm_num)
        hp11 46315008 1 (by decide) (by norm_num) (by norm_num)
    · refine alphaHom_add3_ne_of_not_sqEquiv hnQ E1254_P1 E1254_P2 E1254_P3 T1 ?_
      rw [ha_T1, E1254_alpha_P1, E1254_alpha_P2, E1254_alpha_P3]
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num)
    · refine alphaHom_add3_ne_of_not_sqEquiv hnQ E1254_P1 E1254_P2 E1254_P3 T2 ?_
      rw [ha_T2, E1254_alpha_P1, E1254_alpha_P2, E1254_alpha_P3]
      exact not_sqEquiv_of_mul_eq_prime_mul_not_dvd_sq (by norm_num) (by norm_num)
        hp3 1 461472 (by decide) (by norm_num) (by norm_num)

/-- The Mordell-Weil rank of `E_1254` is at least `3`. -/
theorem mwRank_1254_ge_three : 3 ≤ mwRank 1254 :=
  mwRank_ge_of_linearIndependent (n := 1254) (by norm_num) ![E1254_P1, E1254_P2, E1254_P3]
    E1254_rank_ge_three

/-- The BSD regulator of `![E1254_P1, E1254_P2, E1254_P3]` on `E_1254` is strictly positive. -/
theorem E1254_regulator_pos : 0 < bsdRegulator 1254 ![E1254_P1, E1254_P2, E1254_P3] :=
  bsdRegulator_pos (n := 1254) (by norm_num) ![E1254_P1, E1254_P2, E1254_P3] E1254_rank_ge_three

/-- `1254` is a congruent number. -/
theorem isCongruentNumber_1254 : IsCongruentNumber 1254 := by
  rw [congruent_iff_exists_non_two_torsion 1254 (by norm_num)]
  refine ⟨E1254_P1, fun h2 => ?_⟩
  have hzero : (∑ i : Fin 3, (![(2 : ℤ), 0, 0] : Fin 3 → ℤ) i •
      (![E1254_P1, E1254_P2, E1254_P3] : Fin 3 → _) i) = 0 := by
    simpa [Fin.sum_univ_three, two_zsmul] using h2
  have hc := (linearIndependent_iff.mp E1254_rank_ge_three)
    (Finsupp.onFinset Finset.univ ![(2 : ℤ), 0, 0] (fun i _ => Finset.mem_univ i)) (by
      simpa [Finsupp.linearCombination_apply] using hzero)
  have h20 : (2 : ℤ) = 0 := congrArg (fun f => f 0) hc
  omega

end Bsd389a1
