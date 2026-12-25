import Bsd389a1.Curve5077a1
import Mathlib.Tactic

/-!
# No Rational 2-Torsion on Cremona 5077a1

We prove that the rank-3 elliptic curve `E5077a1 : y^2 + y = x^3 - 7x + 6`
has no rational points of order 2 (`∀ P : E5077a1.toAffine.Point, P + P = 0 → P = 0`)
by reducing to `4 * x^3 - 28 * x + 25 ≠ 0` over `ℚ` and obtaining an immediate
2-adic contradiction in lowest terms.
-/

namespace Bsd389a1

open Bsd389a1.Curve5077a1

section RationalRoot5077

private lemma cleared_denom_cubic_5077a1 {x : ℚ}
    (hx : 4 * x ^ 3 - 28 * x + 25 = 0) :
    4 * x.num ^ 3 - 28 * x.num * (x.den : ℤ) ^ 2 + 25 * (x.den : ℤ) ^ 3 = 0 := by
  have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hden0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hq : (4 * ((x.num : ℚ) / (x.den : ℚ)) ^ 3 - 28 * ((x.num : ℚ) / (x.den : ℚ)) + 25) *
      (x.den : ℚ) ^ 3 = 0 := by
    rw [← hx_eq, hx, zero_mul]
  field_simp [hden0] at hq
  exact_mod_cast (show ((4 * x.num ^ 3 - 28 * x.num * (x.den : ℤ) ^ 2 +
      25 * (x.den : ℤ) ^ 3 : ℤ) : ℚ) = 0 by
    push_cast
    linarith)

private lemma two_dvd_of_pow_three_even {a : ℤ} (h : 2 ∣ a ^ 3) : 2 ∣ a :=
  Int.Prime.dvd_pow' Nat.prime_two h

/-- The 2-division cubic `4 * x^3 - 28 * x + 25` of `E5077a1` has no rational roots. -/
theorem cubic_5077a1_no_rat_root (x : ℚ) :
    4 * x ^ 3 - 28 * x + 25 ≠ 0 := by
  intro hx
  have heqZ := cleared_denom_cubic_5077a1 hx
  set p : ℤ := x.num
  set q : ℤ := (x.den : ℤ)
  have h2_25q3 : 2 ∣ 25 * q ^ 3 :=
    ⟨14 * p * q ^ 2 - 2 * p ^ 3, by linear_combination heqZ⟩
  have h2_q3 : 2 ∣ q ^ 3 := by
    rcases Int.emod_two_eq_zero_or_one (q ^ 3) with h | h
    · exact Int.dvd_of_emod_eq_zero h
    · exfalso
      have h1 : (25 * q ^ 3) % 2 = 1 := by rw [Int.mul_emod, h]; decide
      have h0 : (25 * q ^ 3) % 2 = 0 := Int.emod_eq_zero_of_dvd h2_25q3
      omega
  obtain ⟨q1, hq1⟩ := two_dvd_of_pow_three_even h2_q3
  have h2_p3 : 2 ∣ p ^ 3 := by
    have hp3 : p ^ 3 = 2 * (14 * p * q1 ^ 2 - 25 * q1 ^ 3) := by
      have h4 : 4 * p ^ 3 = 4 * (2 * (14 * p * q1 ^ 2 - 25 * q1 ^ 3)) := by
        rw [hq1] at heqZ
        linear_combination heqZ
      exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h4
    exact ⟨14 * p * q1 ^ 2 - 25 * q1 ^ 3, hp3⟩
  obtain ⟨p1, hp1⟩ := two_dvd_of_pow_three_even h2_p3
  have h2p : 2 ∣ x.num.natAbs := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
    exact ⟨p1, hp1⟩
  have h2q : 2 ∣ x.den := by
    rw [← Int.natCast_dvd_natCast]
    exact ⟨q1, hq1⟩
  have h2gcd : 2 ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h2p h2q
  rw [x.reduced] at h2gcd
  revert h2gcd
  decide

end RationalRoot5077

section TwoTorsion5077

/-- `E5077a1` has no rational points of order `2` (`P + P = 0 → P = 0`). -/
theorem E5077a1_no_two_torsion (P : E5077a1.toAffine.Point) (hP : P + P = 0) : P = 0 := by
  rcases P with _ | ⟨x, y, hns⟩
  · rfl
  · exfalso
    have hy : y = E5077a1.toAffine.negY x y := by
      by_contra hne
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne] at hP
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ hP
    have hy_val : y = -1 / 2 := by
      simp only [E5077a1, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] at hy
      linarith
    have heq : y ^ 2 + y - (x ^ 3 - 7 * x + 6) = 0 := by
      have h1 := (WeierstrassCurve.Affine.equation_iff' x y).mp hns.1
      simp only [E5077a1, WeierstrassCurve.toAffine] at h1
      linear_combination h1
    rw [hy_val] at heq
    apply cubic_5077a1_no_rat_root x
    linarith

end TwoTorsion5077

end Bsd389a1
