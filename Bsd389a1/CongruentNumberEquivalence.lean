import Mathlib.Tactic
import Bsd389a1.CongruentTriangle
import Bsd389a1.CongruentRankBound
import Bsd389a1.RankLowerBounds

/-!
# Exact Equivalence Between Congruent Numbers and Non-2-Torsion Points on `E_n(ℚ)`

Building directly on `Bsd389a1.CongruentTriangle`, `Bsd389a1.CongruentRankBound`, and
`Bsd389a1.RankLowerBounds`, we formalize:

1. `IsCongruentNumber (n : ℤ)`: existence of a rational right triangle `(a, b, c)` with
   `a^2 + b^2 = c^2` and `a * b = 2 * n`.
2. `congruent_iff_exists_non_two_torsion`: for every `n > 0`,
   `IsCongruentNumber n ↔ ∃ P : E_n(ℚ), P + P ≠ 0`.
3. Arithmetic corollaries:
   - `not_isCongruentNumber_one` (from `En1_two_torsion_all` / Fermat's theorem),
   - `isCongruentNumber_5`, `isCongruentNumber_6`, and `isCongruentNumber_34`
     (directly from the elliptic-curve points proven non-torsion in Task 16).
-/

namespace Bsd389a1

open WeierstrassCurve

/-- `n : ℤ` is a congruent number if it is the area `(1/2) * a * b` of a rational right triangle. -/
def IsCongruentNumber (n : ℤ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (n : ℚ)

/-- **Fundamental Congruent-Number Equivalence**:
for every `n > 0`, `n` is a congruent number if and only if `E_n(ℚ)` contains
a rational point not of order dividing `2` (`P + P ≠ 0`). -/
theorem congruent_iff_exists_non_two_torsion (n : ℤ) (hn : 0 < n) :
    IsCongruentNumber n ↔ ∃ P : (En (n : ℚ)).toAffine.Point, P + P ≠ 0 := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hpyth, harea⟩
    have hab_ne : a ≠ b := by
      intro heq
      rw [heq] at hpyth
      have hsq : (2 : ℚ) = 1 * (c / b) ^ 2 := by
        field_simp [hb.ne']
        linarith
      exact not_sqEquiv_two_one ⟨c / b, div_ne_zero hc.ne' hb.ne', hsq⟩
    set x : ℚ := (c / 2) ^ 2
    set y : ℚ := c * (a ^ 2 - b ^ 2) / 8
    have hy0 : y ≠ 0 := by
      intro hy
      have hnum : c * (a ^ 2 - b ^ 2) = 0 := by
        dsimp only [y] at hy
        linarith
      rcases mul_eq_zero.mp hnum with hc0 | hdiff0
      · exact hc.ne' hc0
      · have hsq : a ^ 2 = b ^ 2 := sub_eq_zero.mp hdiff0
        have ha2 : a = b := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
          · rfl
          · linarith
        exact hab_ne ha2
    have hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
      dsimp only [x, y]
      have hid : (a ^ 2 - b ^ 2) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 - 4 * (a * b) ^ 2 := by ring
      calc
        (c * (a ^ 2 - b ^ 2) / 8) ^ 2 = c ^ 2 * (a ^ 2 - b ^ 2) ^ 2 / 64 := by ring
        _ = c ^ 2 * ((a ^ 2 + b ^ 2) ^ 2 - 4 * (a * b) ^ 2) / 64 := by rw [hid]
        _ = c ^ 2 * ((c ^ 2) ^ 2 - 4 * (2 * (n : ℚ)) ^ 2) / 64 := by rw [hpyth, harea]
        _ = ((c / 2) ^ 2) ^ 3 - (n : ℚ) ^ 2 * ((c / 2) ^ 2) := by ring
    let P : (En (n : ℚ)).toAffine.Point := .some x y (En_nonsingular_of_eq hnQ hcurve)
    refine ⟨P, ?_⟩
    have hy_neg : y ≠ (En (n : ℚ)).toAffine.negY x y := by
      intro h_eq
      apply hy0
      have : y = -y := by
        simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using h_eq
      linarith
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg]
    intro h0
    cases h0
  · rintro ⟨P, hP⟩
    rcases P with _ | ⟨x, y, hns⟩
    · exact absurd (zero_add 0) hP
    · have hy0 : y ≠ 0 := by
        intro hy
        apply hP
        have hy_neg : y = (En (n : ℚ)).toAffine.negY x y := by
          simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, hy]
        exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy_neg
      have hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := (En_equation_iff (n : ℚ) x y).mp hns.1
      obtain ⟨ha, hb, hc⟩ := congruent_triangle_pos (n : ℚ) x y hn_pos hy0 hcurve
      obtain ⟨hpyth, harea⟩ := congruent_triangle_of_elliptic (n : ℚ) x y hn_pos hy0 hcurve
      refine ⟨_, _, _, ha, hb, hc, hpyth, ?_⟩
      linarith

/-- **`n = 1` is not a congruent number**, proved via `En1_two_torsion_all`. -/
theorem not_isCongruentNumber_one : ¬ IsCongruentNumber 1 := by
  rw [congruent_iff_exists_non_two_torsion 1 one_pos]
  rintro ⟨P, hP⟩
  exact hP (En1_two_torsion_all P)

/-- **`n = 5` is a congruent number**, from `P_5 = (-4, 6) ∈ E_5(ℚ)`. -/
theorem isCongruentNumber_5 : IsCongruentNumber 5 := by
  rw [congruent_iff_exists_non_two_torsion 5 (by norm_num)]
  exact ⟨E5_P, by simpa [two_zsmul] using E5_point_non_torsion 2 (by norm_num)⟩

/-- **`n = 6` is a congruent number**, from `P_6 = (-3, 9) ∈ E_6(ℚ)`. -/
theorem isCongruentNumber_6 : IsCongruentNumber 6 := by
  rw [congruent_iff_exists_non_two_torsion 6 (by norm_num)]
  exact ⟨E6_P, by simpa [two_zsmul] using E6_point_non_torsion 2 (by norm_num)⟩

/-- **`n = 34` is a congruent number**, from `P_1 = (-16, 120) ∈ E_34(ℚ)`. -/
theorem isCongruentNumber_34 : IsCongruentNumber 34 := by
  rw [congruent_iff_exists_non_two_torsion 34 (by norm_num)]
  refine ⟨E34_P1, ?_⟩
  intro h2
  have h00 := (Fintype.linearIndependent_iff.mp E34_rank_ge_two) ![2, 0] (by
    simpa [Fin.sum_univ_two, two_zsmul] using h2) 0
  norm_num at h00

end Bsd389a1
