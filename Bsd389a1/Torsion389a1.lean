import Bsd389a1.Curve389a1
import Mathlib.Tactic

/-!
# No Rational 2-Torsion on Cremona 389a1

We prove that the elliptic curve `E389a1 : y^2 + y = x^3 + x^2 - 2x` has no
rational points of order 2 (`∀ P : E389a1.toAffine.Point, P + P = 0 → P = 0`)
by reducing to `4 * x^3 + 4 * x^2 - 8 * x + 1 ≠ 0` over `ℚ` and applying
the Rational Root Theorem.
-/

namespace Bsd389a1

section RationalRoot

private lemma cleared_denom_cubic_389a1 {x : ℚ}
    (hx : 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 = 0) :
    4 * x.num ^ 3 + 4 * x.num ^ 2 * (x.den : ℤ) - 8 * x.num * (x.den : ℤ) ^ 2 +
      (x.den : ℤ) ^ 3 = 0 := by
  have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hden0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hq : (4 * ((x.num : ℚ) / (x.den : ℚ)) ^ 3 + 4 * ((x.num : ℚ) / (x.den : ℚ)) ^ 2 -
      8 * ((x.num : ℚ) / (x.den : ℚ)) + 1) * (x.den : ℚ) ^ 3 = 0 := by
    rw [← hx_eq, hx, zero_mul]
  field_simp [hden0] at hq
  have hqZ : (4 * x.num ^ 3 + 4 * x.num ^ 2 * (x.den : ℤ) - 8 * x.num * (x.den : ℤ) ^ 2 +
      (x.den : ℤ) ^ 3 : ℤ) = 0 := by
    exact_mod_cast (show ((4 * x.num ^ 3 + 4 * x.num ^ 2 * (x.den : ℤ) -
        8 * x.num * (x.den : ℤ) ^ 2 + (x.den : ℤ) ^ 3 : ℤ) : ℚ) = 0 by
      push_cast
      linarith)
  exact hqZ

private lemma num_abs_eq_one_of_cubic {p q : ℤ} (hq : 0 < q)
    (hcop : Nat.Coprime p.natAbs q.natAbs)
    (heq : 4 * p ^ 3 + 4 * p ^ 2 * q - 8 * p * q ^ 2 + q ^ 3 = 0) :
    p = 1 ∨ p = -1 := by
  have hp_dvd_q3 : p ∣ q ^ 3 :=
    ⟨-(4 * p ^ 2 + 4 * p * q - 8 * q ^ 2), by linear_combination heq⟩
  have hp_nat : p.natAbs ∣ q.natAbs ^ 3 := by
    have hq_nat : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hq.le
    rw [← Int.natCast_dvd_natCast, Int.natCast_pow, hq_nat, Int.natAbs_dvd]
    exact hp_dvd_q3
  have hcop3 : Nat.Coprime p.natAbs (q.natAbs ^ 3) := hcop.pow_right 3
  have hp_dvd1 : p.natAbs ∣ 1 := by
    rw [← hcop3.gcd_eq_one]
    exact Nat.dvd_gcd dvd_rfl hp_nat
  have hp1 : p.natAbs = 1 := Nat.dvd_one.mp hp_dvd1
  omega

private lemma den_dvd_four_of_cubic {p : ℤ} {q : ℕ}
    (hcop : Nat.Coprime p.natAbs q)
    (heq : 4 * p ^ 3 + 4 * p ^ 2 * (q : ℤ) - 8 * p * (q : ℤ) ^ 2 + (q : ℤ) ^ 3 = 0) :
    q ∣ 4 := by
  have hq_dvd : (q : ℤ) ∣ 4 * p ^ 3 :=
    ⟨-(4 * p ^ 2 - 8 * p * (q : ℤ) + (q : ℤ) ^ 2), by linear_combination heq⟩
  have hq_nat : q ∣ 4 * p.natAbs ^ 3 := by
    have h1 : q ∣ (4 * p ^ 3).natAbs := by
      rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
      exact hq_dvd
    have h2 : (4 * p ^ 3).natAbs = 4 * p.natAbs ^ 3 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      rfl
    rwa [h2] at h1
  have hcop3 : Nat.Coprime q (p.natAbs ^ 3) := hcop.symm.pow_right 3
  exact hcop3.dvd_of_dvd_mul_right hq_nat

/-- The 2-division cubic `4 * x^3 + 4 * x^2 - 8 * x + 1` of `E389a1` has no rational roots. -/
theorem cubic_389a1_no_rat_root (x : ℚ) :
    4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 ≠ 0 := by
  intro hx
  have heqZ := cleared_denom_cubic_389a1 hx
  have hq_pos : 0 < (x.den : ℤ) := Int.natCast_pos.mpr x.pos
  have hcop : Nat.Coprime x.num.natAbs (x.den : ℤ).natAbs := by simpa using x.reduced
  have hp_cases := num_abs_eq_one_of_cubic hq_pos hcop heqZ
  have hq_dvd4 := den_dvd_four_of_cubic x.reduced heqZ
  have hq_le4 : x.den ≤ 4 := Nat.le_of_dvd (by decide) hq_dvd4
  have hq_ne0 : x.den ≠ 0 := x.den_nz
  rw [← Rat.num_div_den x] at hx
  interval_cases hden : x.den
  · exact hq_ne0 rfl
  all_goals
    try (exfalso; revert hq_dvd4; decide)
  all_goals
    rcases hp_cases with hp | hp <;>
    · rw [hp] at hx
      norm_num at hx

end RationalRoot

section TwoTorsion

/-- `E389a1` has no rational points of order `2` (`P + P = 0 → P = 0`). -/
theorem E389a1_no_two_torsion (P : E389a1.toAffine.Point) (hP : P + P = 0) : P = 0 := by
  rcases P with _ | ⟨x, y, hns⟩
  · rfl
  · exfalso
    have hy : y = E389a1.toAffine.negY x y := by
      by_contra hne
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne] at hP
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ hP
    have hy_val : y = -1 / 2 := by
      simp only [E389a1, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] at hy
      linarith
    have heq : y ^ 2 + y - (x ^ 3 + x ^ 2 - 2 * x) = 0 := by
      have h1 := (WeierstrassCurve.Affine.equation_iff' x y).mp hns.1
      simp only [E389a1, WeierstrassCurve.toAffine] at h1
      linear_combination h1
    rw [hy_val] at heq
    apply cubic_389a1_no_rat_root x
    linarith

end TwoTorsion

end Bsd389a1
