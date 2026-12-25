import Mathlib.Tactic
import Bsd389a1.RankLowerBounds
import Bsd389a1.RegulatorPositivity
import Bsd389a1.MordellWeilRank
import Bsd389a1.CongruentNumberEquivalence

/-!
# Formal Rank `≥ 2`, Positive `2 × 2` BSD Regulators, and Congruent-Number Proofs for `E_41` and `E_65`

Building directly on `Bsd389a1.RankLowerBounds`, `Bsd389a1.RegulatorPositivity`,
`Bsd389a1.MordellWeilRank`, and `Bsd389a1.CongruentNumberEquivalence`:

1. **`E_41 : y^2 = x^3 - 41^2 x`** with `E41_P1 = (-9, 120)` and `E41_P2 = (841, 24360)`:
   - `E41_rank_ge_two : LinearIndependent ℤ ![E41_P1, E41_P2]`
   - `mwRank_41_ge_two : 2 ≤ mwRank 41`
   - `E41_regulator_pos : 0 < bsdRegulator 41 ![E41_P1, E41_P2]`
   - `isCongruentNumber_41 : IsCongruentNumber 41`

2. **`E_65 : y^2 = x^3 - 65^2 x`** with `E65_P1 = (-25, 300)` and `E65_P2 = (-16, 252)`:
   - `E65_rank_ge_two : LinearIndependent ℤ ![E65_P1, E65_P2]`
   - `mwRank_65_ge_two : 2 ≤ mwRank 65`
   - `E65_regulator_pos : 0 < bsdRegulator 65 ![E65_P1, E65_P2]`
   - `isCongruentNumber_65 : IsCongruentNumber 65`
-/

namespace Bsd389a1

open WeierstrassCurve

section CurveE41

private lemma E41_P1_ns : (En 41).toAffine.Nonsingular (-9) 120 :=
  En_nonsingular_of_eq (by norm_num) (by norm_num)

private lemma E41_P2_ns : (En 41).toAffine.Nonsingular 841 24360 :=
  En_nonsingular_of_eq (by norm_num) (by norm_num)

def E41_P1 : (En 41).toAffine.Point := .some (-9) 120 E41_P1_ns
def E41_P2 : (En 41).toAffine.Point := .some 841 24360 E41_P2_ns

private lemma E41_P1_add_P2_eq :
    E41_P1 + E41_P2 =
      .some (-135424 / 7225) (96952176 / 614125)
        (En_nonsingular_of_eq (by norm_num) (by norm_num)) := by
  dsimp [E41_P1, E41_P2]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num : (-9 : ℚ) ≠ 841)]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope]
    norm_num
  · simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
      WeierstrassCurve.Affine.negY]
    norm_num

/-- `P₁ = (-9, 120)` and `P₂ = (841, 24360)` are `ℤ`-linearly independent on `E_41`. -/
theorem E41_rank_ge_two : LinearIndependent ℤ ![E41_P1, E41_P2] := by
  refine linearIndependent_of_deltaHom_descent (n := 41) (by norm_num) ![E41_P1, E41_P2]
    fun e he01 he_ne => ?_
  rcases he01 0 with h0 | h0 <;> rcases he01 1 with h1 | h1
  · exfalso; apply he_ne; ext i; fin_cases i <;> [exact h0; exact h1]
  · have hQ : (∑ i : Fin 2, e i • (![E41_P1, E41_P2] i)) = E41_P2 := by
      simp [Fin.sum_univ_two, h0, h1]
    rw [hQ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have hb : betaHom (n := 41) (by norm_num) E41_P2 = 0 := congrArg Prod.snd heq
      have hsq := (betaHom_eq_zero_iff (n := 41) (by norm_num) E41_P2).mp hb
      simp only [E41_P2, beta_some_ne_n (by norm_num : (841 : ℚ) ≠ 41)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 20) (p := 2) (c := 1)
        Nat.prime_two (by decide) (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (n := 41) (by norm_num) E41_P2 =
          alphaHom (n := 41) (by norm_num)
            (.some 0 0 (En_nonsingular_of_eq (n := 41) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (n := 41) (by norm_num) E41_P2 _).mp ha
      simp only [E41_P2, alpha_some_ne_zero (by norm_num : (841 : ℚ) ≠ 0),
        alpha_some_zero] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) hsq.symm
    · intro heq
      have ha : alphaHom (n := 41) (by norm_num) E41_P2 =
          alphaHom (n := 41) (by norm_num)
            (.some 41 0 (En_nonsingular_of_eq (n := 41) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (n := 41) (by norm_num) E41_P2 _).mp ha
      simp only [E41_P2, alpha_some_ne_zero (by norm_num : (841 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (41 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 29) (p := 41) (c := 1)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (n := 41) (by norm_num) E41_P2 =
          alphaHom (n := 41) (by norm_num)
            (.some (-41) 0 (En_nonsingular_of_eq (n := 41) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (n := 41) (by norm_num) E41_P2 _).mp ha
      simp only [E41_P2, alpha_some_ne_zero (by norm_num : (841 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (-41 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) hsq.symm
  · have hQ : (∑ i : Fin 2, e i • (![E41_P1, E41_P2] i)) = E41_P1 := by
      simp [Fin.sum_univ_two, h0, h1]
    rw [hQ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have ha : alphaHom (n := 41) (by norm_num) E41_P1 = 0 := congrArg Prod.fst heq
      have hsq := (alphaHom_eq_zero_iff (n := 41) (by norm_num) E41_P1).mp ha
      simp only [E41_P1, alpha_some_ne_zero (by norm_num : (-9 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) one_pos hsq
    · intro heq
      have hb : betaHom (n := 41) (by norm_num) E41_P1 =
          betaHom (n := 41) (by norm_num)
            (.some 0 0 (En_nonsingular_of_eq (n := 41) (by norm_num) (by ring))) :=
        congrArg Prod.snd heq
      have hsq := (betaHom_eq_iff (n := 41) (by norm_num) E41_P1 _).mp hb
      simp only [E41_P1, beta_some_ne_n (by norm_num : (-9 : ℚ) ≠ 41),
        beta_some_ne_n (by norm_num : (0 : ℚ) ≠ 41)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 5) (p := 41) (c := 2)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (n := 41) (by norm_num) E41_P1 =
          alphaHom (n := 41) (by norm_num)
            (.some 41 0 (En_nonsingular_of_eq (n := 41) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (n := 41) (by norm_num) E41_P1 _).mp ha
      simp only [E41_P1, alpha_some_ne_zero (by norm_num : (-9 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (41 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (n := 41) (by norm_num) E41_P1 =
          alphaHom (n := 41) (by norm_num)
            (.some (-41) 0 (En_nonsingular_of_eq (n := 41) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (n := 41) (by norm_num) E41_P1 _).mp ha
      simp only [E41_P1, alpha_some_ne_zero (by norm_num : (-9 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (-41 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 3) (p := 41) (c := 1)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
  · have hQ : (∑ i : Fin 2, e i • (![E41_P1, E41_P2] i)) = E41_P1 + E41_P2 := by
      simp [Fin.sum_univ_two, h0, h1]
    set P12 : (En 41).toAffine.Point :=
      .some (-135424 / 7225) (96952176 / 614125) (En_nonsingular_of_eq (by norm_num) (by norm_num))
    rw [hQ, E41_P1_add_P2_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have ha : alphaHom (n := 41) (by norm_num) P12 = 0 := congrArg Prod.fst heq
      have hsq := (alphaHom_eq_zero_iff (n := 41) (by norm_num) P12).mp ha
      simp only [P12, alpha_some_ne_zero (by norm_num : (-135424 / 7225 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) one_pos hsq
    · intro heq
      have hb : betaHom (n := 41) (by norm_num) P12 =
          betaHom (n := 41) (by norm_num)
            (.some 0 0 (En_nonsingular_of_eq (n := 41) (by norm_num) (by ring))) :=
        congrArg Prod.snd heq
      have hsq := (betaHom_eq_iff (n := 41) (by norm_num) P12 _).mp hb
      simp only [P12, beta_some_ne_n (by norm_num : (-135424 / 7225 : ℚ) ≠ 41),
        beta_some_ne_n (by norm_num : (0 : ℚ) ≠ 41)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 657 / 85) (p := 41) (c := 1)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (n := 41) (by norm_num) P12 =
          alphaHom (n := 41) (by norm_num)
            (.some 41 0 (En_nonsingular_of_eq (n := 41) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (n := 41) (by norm_num) P12 _).mp ha
      simp only [P12, alpha_some_ne_zero (by norm_num : (-135424 / 7225 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (41 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (n := 41) (by norm_num) P12 =
          alphaHom (n := 41) (by norm_num)
            (.some (-41) 0 (En_nonsingular_of_eq (n := 41) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (n := 41) (by norm_num) P12 _).mp ha
      simp only [P12, alpha_some_ne_zero (by norm_num : (-135424 / 7225 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (-41 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 368 / 85) (p := 41) (c := 1)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq

theorem mwRank_41_ge_two : 2 ≤ mwRank 41 :=
  mwRank_ge_of_linearIndependent (by norm_num) ![E41_P1, E41_P2] E41_rank_ge_two

theorem E41_regulator_pos : 0 < bsdRegulator 41 ![E41_P1, E41_P2] :=
  bsdRegulator_pos (by norm_num) ![E41_P1, E41_P2] E41_rank_ge_two

theorem isCongruentNumber_41 : IsCongruentNumber 41 := by
  rw [congruent_iff_exists_non_two_torsion 41 (by norm_num)]
  refine ⟨E41_P1, ?_⟩
  intro h2
  have h00 := (Fintype.linearIndependent_iff.mp E41_rank_ge_two) ![2, 0] (by
    simpa [Fin.sum_univ_two, two_zsmul] using h2) 0
  norm_num at h00

end CurveE41

section CurveE65

private lemma E65_P1_add_P2_eq :
    E65_P1 + E65_P2 =
      .some (625 / 9) (5500 / 27) (En_nonsingular_of_eq (by norm_num) (by norm_num)) := by
  dsimp [E65_P1, E65_P2]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num : (-25 : ℚ) ≠ -16)]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope]
    norm_num
  · simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
      WeierstrassCurve.Affine.negY]
    norm_num

/-- `P₁ = (-25, 300)` and `P₂ = (-16, 252)` are `ℤ`-linearly independent on `E_65`. -/
theorem E65_rank_ge_two : LinearIndependent ℤ ![E65_P1, E65_P2] := by
  refine linearIndependent_of_deltaHom_descent (n := 65) (by norm_num) ![E65_P1, E65_P2]
    fun e he01 he_ne => ?_
  rcases he01 0 with h0 | h0 <;> rcases he01 1 with h1 | h1
  · exfalso; apply he_ne; ext i; fin_cases i <;> [exact h0; exact h1]
  · have hQ : (∑ i : Fin 2, e i • (![E65_P1, E65_P2] i)) = E65_P2 := by
      simp [Fin.sum_univ_two, h0, h1]
    rw [hQ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have ha : alphaHom (n := 65) (by norm_num) E65_P2 = 0 := congrArg Prod.fst heq
      have hsq := (alphaHom_eq_zero_iff (n := 65) (by norm_num) E65_P2).mp ha
      simp only [E65_P2, alpha_some_ne_zero (by norm_num : (-16 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) one_pos hsq
    · intro heq
      have hb : betaHom (n := 65) (by norm_num) E65_P2 =
          betaHom (n := 65) (by norm_num)
            (.some 0 0 (En_nonsingular_of_eq (n := 65) (by norm_num) (by ring))) :=
        congrArg Prod.snd heq
      have hsq := (betaHom_eq_iff (n := 65) (by norm_num) E65_P2 _).mp hb
      simp only [E65_P2, beta_some_ne_n (by norm_num : (-16 : ℚ) ≠ 65),
        beta_some_ne_n (by norm_num : (0 : ℚ) ≠ 65)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 9) (p := 13) (c := 5)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (n := 65) (by norm_num) E65_P2 =
          alphaHom (n := 65) (by norm_num)
            (.some 65 0 (En_nonsingular_of_eq (n := 65) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (n := 65) (by norm_num) E65_P2 _).mp ha
      simp only [E65_P2, alpha_some_ne_zero (by norm_num : (-16 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (65 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (n := 65) (by norm_num) E65_P2 =
          alphaHom (n := 65) (by norm_num)
            (.some (-65) 0 (En_nonsingular_of_eq (n := 65) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (n := 65) (by norm_num) E65_P2 _).mp ha
      simp only [E65_P2, alpha_some_ne_zero (by norm_num : (-16 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (-65 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 4) (p := 13) (c := 5)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
  · have hQ : (∑ i : Fin 2, e i • (![E65_P1, E65_P2] i)) = E65_P1 := by
      simp [Fin.sum_univ_two, h0, h1]
    rw [hQ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have ha : alphaHom (n := 65) (by norm_num) E65_P1 = 0 := congrArg Prod.fst heq
      have hsq := (alphaHom_eq_zero_iff (n := 65) (by norm_num) E65_P1).mp ha
      simp only [E65_P1, alpha_some_ne_zero (by norm_num : (-25 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) one_pos hsq
    · intro heq
      have hb : betaHom (n := 65) (by norm_num) E65_P1 =
          betaHom (n := 65) (by norm_num)
            (.some 0 0 (En_nonsingular_of_eq (n := 65) (by norm_num) (by ring))) :=
        congrArg Prod.snd heq
      have hsq := (betaHom_eq_iff (n := 65) (by norm_num) E65_P1 _).mp hb
      simp only [E65_P1, beta_some_ne_n (by norm_num : (-25 : ℚ) ≠ 65),
        beta_some_ne_n (by norm_num : (0 : ℚ) ≠ 65)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 15) (p := 13) (c := 2)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (n := 65) (by norm_num) E65_P1 =
          alphaHom (n := 65) (by norm_num)
            (.some 65 0 (En_nonsingular_of_eq (n := 65) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (n := 65) (by norm_num) E65_P1 _).mp ha
      simp only [E65_P1, alpha_some_ne_zero (by norm_num : (-25 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (65 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (n := 65) (by norm_num) E65_P1 =
          alphaHom (n := 65) (by norm_num)
            (.some (-65) 0 (En_nonsingular_of_eq (n := 65) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (n := 65) (by norm_num) E65_P1 _).mp ha
      simp only [E65_P1, alpha_some_ne_zero (by norm_num : (-25 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (-65 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 5) (p := 13) (c := 5)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
  · have hQ : (∑ i : Fin 2, e i • (![E65_P1, E65_P2] i)) = E65_P1 + E65_P2 := by
      simp [Fin.sum_univ_two, h0, h1]
    set P12 : (En 65).toAffine.Point :=
      .some (625 / 9) (5500 / 27) (En_nonsingular_of_eq (by norm_num) (by norm_num))
    rw [hQ, E65_P1_add_P2_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have hb : betaHom (n := 65) (by norm_num) P12 = 0 := congrArg Prod.snd heq
      have hsq := (betaHom_eq_zero_iff (n := 65) (by norm_num) P12).mp hb
      simp only [P12, beta_some_ne_n (by norm_num : (625 / 9 : ℚ) ≠ 65)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 2 / 3) (p := 2) (c := 5)
        Nat.prime_two (by decide) (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (n := 65) (by norm_num) P12 =
          alphaHom (n := 65) (by norm_num)
            (.some 0 0 (En_nonsingular_of_eq (n := 65) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (n := 65) (by norm_num) P12 _).mp ha
      simp only [P12, alpha_some_ne_zero (by norm_num : (625 / 9 : ℚ) ≠ 0), alpha_some_zero] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) hsq.symm
    · intro heq
      have ha : alphaHom (n := 65) (by norm_num) P12 =
          alphaHom (n := 65) (by norm_num)
            (.some 65 0 (En_nonsingular_of_eq (n := 65) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (n := 65) (by norm_num) P12 _).mp ha
      simp only [P12, alpha_some_ne_zero (by norm_num : (625 / 9 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (65 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 25 / 3) (p := 13) (c := 5)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (n := 65) (by norm_num) P12 =
          alphaHom (n := 65) (by norm_num)
            (.some (-65) 0 (En_nonsingular_of_eq (n := 65) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (n := 65) (by norm_num) P12 _).mp ha
      simp only [P12, alpha_some_ne_zero (by norm_num : (625 / 9 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (-65 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) hsq.symm

theorem mwRank_65_ge_two : 2 ≤ mwRank 65 :=
  mwRank_ge_of_linearIndependent (by norm_num) ![E65_P1, E65_P2] E65_rank_ge_two

theorem E65_regulator_pos : 0 < bsdRegulator 65 ![E65_P1, E65_P2] :=
  bsdRegulator_pos (by norm_num) ![E65_P1, E65_P2] E65_rank_ge_two

theorem isCongruentNumber_65 : IsCongruentNumber 65 := by
  rw [congruent_iff_exists_non_two_torsion 65 (by norm_num)]
  refine ⟨E65_P1, ?_⟩
  intro h2
  have h00 := (Fintype.linearIndependent_iff.mp E65_rank_ge_two) ![2, 0] (by
    simpa [Fin.sum_univ_two, two_zsmul] using h2) 0
  norm_num at h00

end CurveE65

end Bsd389a1
