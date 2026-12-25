import Mathlib.Tactic

namespace Bsd389a1

section Helpers

private lemma abs_y_ne_zero {y : ℚ} (hy : y ≠ 0) : |y| ≠ 0 :=
  abs_ne_zero.mpr hy

private lemma x_ne_zero_of_curve {n x y : ℚ} (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x) : x ≠ 0 := by
  intro hx
  apply hy
  have hy2 : y ^ 2 = 0 := by
    rw [hcurve, hx]
    ring
  exact sq_eq_zero_iff.mp hy2

private lemma x_sq_sub_n_sq_ne_zero_of_curve {n x y : ℚ} (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x) : x ^ 2 - n ^ 2 ≠ 0 := by
  intro hdiff
  apply hy
  have hfac : x ^ 3 - n ^ 2 * x = x * (x ^ 2 - n ^ 2) := by ring
  have hy2 : y ^ 2 = 0 := by
    rw [hcurve, hfac, hdiff]
    ring
  exact sq_eq_zero_iff.mp hy2

private lemma abs_prod_eq_abs_y_sq {n x y : ℚ}
    (hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    |x ^ 2 - n ^ 2| * |x| = |y| ^ 2 := by
  rw [← abs_mul, sq_abs]
  have hfac : (x ^ 2 - n ^ 2) * x = y ^ 2 := by
    rw [hcurve]
    ring
  rw [hfac, abs_of_nonneg (sq_nonneg y)]

end Helpers

/-- Given `n, x, y : ℚ` with `y ≠ 0`, the sides `a = |x^2 - n^2| / |y|`,
`b = 2 * n * |x| / |y|`, and `c = (x^2 + n^2) / |y|` satisfy Pythagoras' theorem. -/
theorem congruent_triangle_pythagoras (n x y : ℚ) (hy : y ≠ 0) :
    let a : ℚ := |x ^ 2 - n ^ 2| / |y|
    let b : ℚ := 2 * n * |x| / |y|
    let c : ℚ := (x ^ 2 + n ^ 2) / |y|
    a ^ 2 + b ^ 2 = c ^ 2 := by
  intro a b c
  have habs : |y| ≠ 0 := abs_y_ne_zero hy
  dsimp only [a, b, c]
  field_simp [habs]
  rw [sq_abs, sq_abs]
  ring

/-- Given `n, x, y : ℚ` with `y ≠ 0` and `y^2 = x^3 - n^2 * x`,
the sides `a = |x^2 - n^2| / |y|` and `b = 2 * n * |x| / |y|` give triangle area `n`. -/
theorem congruent_triangle_area (n x y : ℚ) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    let a : ℚ := |x ^ 2 - n ^ 2| / |y|
    let b : ℚ := 2 * n * |x| / |y|
    (1 / 2 : ℚ) * a * b = n := by
  intro a b
  have habs : |y| ≠ 0 := abs_y_ne_zero hy
  have hprod : |x ^ 2 - n ^ 2| * |x| = |y| ^ 2 := abs_prod_eq_abs_y_sq hcurve
  dsimp only [a, b]
  field_simp [habs]
  rw [mul_assoc, hprod]

/-- Given `n, x, y : ℚ` with `n > 0`, `y ≠ 0`, and `y^2 = x^3 - n^2 * x`,
all three side lengths `a`, `b`, `c` are strictly positive. -/
theorem congruent_triangle_pos (n x y : ℚ) (hn : n > 0) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    let a : ℚ := |x ^ 2 - n ^ 2| / |y|
    let b : ℚ := 2 * n * |x| / |y|
    let c : ℚ := (x ^ 2 + n ^ 2) / |y|
    a > 0 ∧ b > 0 ∧ c > 0 := by
  intro a b c
  have habs : 0 < |y| := abs_pos.mpr hy
  have hx : x ≠ 0 := x_ne_zero_of_curve hy hcurve
  have hdiff : x ^ 2 - n ^ 2 ≠ 0 := x_sq_sub_n_sq_ne_zero_of_curve hy hcurve
  refine ⟨?_, ?_, ?_⟩
  · exact div_pos (abs_pos.mpr hdiff) habs
  · exact div_pos (mul_pos (mul_pos (by norm_num) hn) (abs_pos.mpr hx)) habs
  · exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hn)) habs

/-- Main theorem: any rational point `(x, y)` with `y ≠ 0` on `y^2 = x^3 - n^2 * x`
(`n > 0`) yields rational right-triangle sides `(a, b, c)` with area `n`. -/
theorem congruent_triangle_of_elliptic (n x y : ℚ) (_hn : n > 0) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    let a : ℚ := |x ^ 2 - n ^ 2| / |y|
    let b : ℚ := 2 * n * |x| / |y|
    let c : ℚ := (x ^ 2 + n ^ 2) / |y|
    a ^ 2 + b ^ 2 = c ^ 2 ∧ (1 / 2 : ℚ) * a * b = n :=
  ⟨congruent_triangle_pythagoras n x y hy, congruent_triangle_area n x y hy hcurve⟩

/-- Instantiation for `n = 34` using the point `(-16, 120)` on `y^2 = x^3 - 34^2 * x`. -/
theorem congruent_triangle_34 :
    let a : ℚ := |(-16 : ℚ) ^ 2 - 34 ^ 2| / |(120 : ℚ)|
    let b : ℚ := 2 * 34 * |(-16 : ℚ)| / |(120 : ℚ)|
    let c : ℚ := ((-16 : ℚ) ^ 2 + 34 ^ 2) / |(120 : ℚ)|
    a ^ 2 + b ^ 2 = c ^ 2 ∧ (1 / 2 : ℚ) * a * b = 34 :=
  congruent_triangle_of_elliptic 34 (-16) 120 (by norm_num) (by norm_num) (by norm_num)

/-- Explicit reduced rational side lengths `(15/2, 136/15, 353/30)` for `n = 34`. -/
theorem congruent_triangle_34_sides :
    |(-16 : ℚ) ^ 2 - 34 ^ 2| / |(120 : ℚ)| = 15 / 2 ∧
    2 * 34 * |(-16 : ℚ)| / |(120 : ℚ)| = 136 / 15 ∧
    ((-16 : ℚ) ^ 2 + 34 ^ 2) / |(120 : ℚ)| = 353 / 30 := by
  norm_num

/-- Instantiation for `n = 41` using the point `(-9, 120)` on `y^2 = x^3 - 41^2 * x`. -/
theorem congruent_triangle_41 :
    let a : ℚ := |(-9 : ℚ) ^ 2 - 41 ^ 2| / |(120 : ℚ)|
    let b : ℚ := 2 * 41 * |(-9 : ℚ)| / |(120 : ℚ)|
    let c : ℚ := ((-9 : ℚ) ^ 2 + 41 ^ 2) / |(120 : ℚ)|
    a ^ 2 + b ^ 2 = c ^ 2 ∧ (1 / 2 : ℚ) * a * b = 41 :=
  congruent_triangle_of_elliptic 41 (-9) 120 (by norm_num) (by norm_num) (by norm_num)

/-- Explicit reduced rational side lengths `(40/3, 123/20, 881/60)` for `n = 41`. -/
theorem congruent_triangle_41_sides :
    |(-9 : ℚ) ^ 2 - 41 ^ 2| / |(120 : ℚ)| = 40 / 3 ∧
    2 * 41 * |(-9 : ℚ)| / |(120 : ℚ)| = 123 / 20 ∧
    ((-9 : ℚ) ^ 2 + 41 ^ 2) / |(120 : ℚ)| = 881 / 60 := by
  norm_num

/-- Instantiation for `n = 65` using `P1 = (-25, 300)` on `y^2 = x^3 - 65^2 * x`. -/
theorem congruent_triangle_65 :
    let a : ℚ := |(-25 : ℚ) ^ 2 - 65 ^ 2| / |(300 : ℚ)|
    let b : ℚ := 2 * 65 * |(-25 : ℚ)| / |(300 : ℚ)|
    let c : ℚ := ((-25 : ℚ) ^ 2 + 65 ^ 2) / |(300 : ℚ)|
    a ^ 2 + b ^ 2 = c ^ 2 ∧ (1 / 2 : ℚ) * a * b = 65 :=
  congruent_triangle_of_elliptic 65 (-25) 300 (by norm_num) (by norm_num) (by norm_num)

/-- Positivity of side lengths for `n = 65` from `P1 = (-25, 300)`. -/
theorem congruent_triangle_65_pos :
    let a : ℚ := |(-25 : ℚ) ^ 2 - 65 ^ 2| / |(300 : ℚ)|
    let b : ℚ := 2 * 65 * |(-25 : ℚ)| / |(300 : ℚ)|
    let c : ℚ := ((-25 : ℚ) ^ 2 + 65 ^ 2) / |(300 : ℚ)|
    a > 0 ∧ b > 0 ∧ c > 0 :=
  congruent_triangle_pos 65 (-25) 300 (by norm_num) (by norm_num) (by norm_num)

/-- Explicit reduced rational side lengths `(12, 65/6, 97/6)` for `n = 65` from `(-25, 300)`. -/
theorem congruent_triangle_65_sides :
    |(-25 : ℚ) ^ 2 - 65 ^ 2| / |(300 : ℚ)| = 12 ∧
    2 * 65 * |(-25 : ℚ)| / |(300 : ℚ)| = 65 / 6 ∧
    ((-25 : ℚ) ^ 2 + 65 ^ 2) / |(300 : ℚ)| = 97 / 6 := by
  norm_num

/-- Second instantiation for `n = 65` using `P2 = (-16, 252)` on `y^2 = x^3 - 65^2 * x`. -/
theorem congruent_triangle_65_alt :
    let a : ℚ := |(-16 : ℚ) ^ 2 - 65 ^ 2| / |(252 : ℚ)|
    let b : ℚ := 2 * 65 * |(-16 : ℚ)| / |(252 : ℚ)|
    let c : ℚ := ((-16 : ℚ) ^ 2 + 65 ^ 2) / |(252 : ℚ)|
    a ^ 2 + b ^ 2 = c ^ 2 ∧ (1 / 2 : ℚ) * a * b = 65 :=
  congruent_triangle_of_elliptic 65 (-16) 252 (by norm_num) (by norm_num) (by norm_num)

/-- Positivity of side lengths for `n = 65` from `P2 = (-16, 252)`. -/
theorem congruent_triangle_65_alt_pos :
    let a : ℚ := |(-16 : ℚ) ^ 2 - 65 ^ 2| / |(252 : ℚ)|
    let b : ℚ := 2 * 65 * |(-16 : ℚ)| / |(252 : ℚ)|
    let c : ℚ := ((-16 : ℚ) ^ 2 + 65 ^ 2) / |(252 : ℚ)|
    a > 0 ∧ b > 0 ∧ c > 0 :=
  congruent_triangle_pos 65 (-16) 252 (by norm_num) (by norm_num) (by norm_num)

/-- Explicit reduced rational side lengths `(63/4, 520/63, 4481/252)` for `n = 65` from `(-16, 252)`. -/
theorem congruent_triangle_65_alt_sides :
    |(-16 : ℚ) ^ 2 - 65 ^ 2| / |(252 : ℚ)| = 63 / 4 ∧
    2 * 65 * |(-16 : ℚ)| / |(252 : ℚ)| = 520 / 63 ∧
    ((-16 : ℚ) ^ 2 + 65 ^ 2) / |(252 : ℚ)| = 4481 / 252 := by
  norm_num

end Bsd389a1
