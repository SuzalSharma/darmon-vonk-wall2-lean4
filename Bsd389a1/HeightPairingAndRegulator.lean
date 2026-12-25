import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import Bsd389a1.CanonicalHeight

/-!
# Néron–Tate Height Pairing, Parallelogram Law, and BSD Regulator

Building on `Bsd389a1.CanonicalHeight`, we prove:

1. **Naive-height parallelogram inequality** (`abs_logHeight_parallelogram`):
   using the symmetric rational expressions for `x(P + Q) + x(P - Q)` and
   `x(P + Q) * x(P - Q)` on `E_n : y^2 = x^3 - n^2 x`, together with Silverman's
   symmetry substitution `(P + Q, P - Q)`.
2. **Exact Néron–Tate Parallelogram Law** (`canonicalHeight_parallelogram`):
   `ĥ(P + Q) + ĥ(P - Q) = 2 * ĥ(P) + 2 * ĥ(Q)`.
3. **Néron–Tate Height Pairing & BSD Regulator** (`heightPairing`, `bsdRegulator`):
   symmetry, quadratic diagonal `⟨P, P⟩ = ĥ(P)`, bilinearity (`heightPairing_add_left`,
   `heightPairing_add_right`), and the `r × r` determinant regulator `Matrix.det`.
-/

namespace Bsd389a1

open WeierstrassCurve Filter Topology

section NaiveParallelogram

private lemma coprime_prod_gcd_sum_mul {u₁ u₂ : ℤ} {v₁ v₂ : ℕ}
    (h1 : Nat.Coprime u₁.natAbs v₁) (h2 : Nat.Coprime u₂.natAbs v₂) :
    Nat.Coprime (v₁ * v₂) (Nat.gcd (u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)).natAbs (u₁ * u₂).natAbs) := by
  by_contra hnc
  obtain ⟨p, hp, hp_v, hp_g⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hp_s : p ∣ (u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)).natAbs := dvd_trans hp_g (Nat.gcd_dvd_left _ _)
  have hp_p : p ∣ (u₁ * u₂).natAbs := dvd_trans hp_g (Nat.gcd_dvd_right _ _)
  rw [Int.natAbs_mul] at hp_p
  have hpZ : (p : ℤ) ∣ u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ) := Int.natCast_dvd.mpr hp_s
  rcases hp.dvd_mul.mp hp_p with hpu1 | hpu2
  · have hp_v1_or_v2 : p ∣ v₁ ∨ p ∣ v₂ := hp.dvd_mul.mp hp_v
    have hnot_v1 : ¬ p ∣ v₁ := fun hv1 => hp.not_dvd_one (Nat.dvd_gcd hpu1 hv1 |>.trans (by rw [h1.gcd_eq_one]))
    have hp_v2 : p ∣ v₂ := hp_v1_or_v2.resolve_left hnot_v1
    have hpu1Z : (p : ℤ) ∣ u₁ := Int.natCast_dvd.mpr hpu1
    have hpu2v1Z : (p : ℤ) ∣ u₂ * (v₁ : ℤ) := by
      have : u₂ * (v₁ : ℤ) = (u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)) - u₁ * (v₂ : ℤ) := by ring
      rw [this]
      exact dvd_sub hpZ (dvd_mul_of_dvd_left hpu1Z _)
    have hp_u2v1 : p ∣ u₂.natAbs * v₁ := by
      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hpu2v1Z
    have hpu2 : p ∣ u₂.natAbs := (hp.dvd_mul.mp hp_u2v1).resolve_right hnot_v1
    exact hp.not_dvd_one ((Nat.dvd_gcd hpu2 hp_v2).trans (by rw [h2.gcd_eq_one]))
  · have hp_v1_or_v2 : p ∣ v₁ ∨ p ∣ v₂ := hp.dvd_mul.mp hp_v
    have hnot_v2 : ¬ p ∣ v₂ := fun hv2 => hp.not_dvd_one (Nat.dvd_gcd hpu2 hv2 |>.trans (by rw [h2.gcd_eq_one]))
    have hp_v1 : p ∣ v₁ := hp_v1_or_v2.resolve_right hnot_v2
    have hpu2Z : (p : ℤ) ∣ u₂ := Int.natCast_dvd.mpr hpu2
    have hpu1v2Z : (p : ℤ) ∣ u₁ * (v₂ : ℤ) := by
      have : u₁ * (v₂ : ℤ) = (u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)) - u₂ * (v₁ : ℤ) := by ring
      rw [this]
      exact dvd_sub hpZ (dvd_mul_of_dvd_left hpu2Z _)
    have hp_u1v2 : p ∣ u₁.natAbs * v₂ := by
      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hpu1v2Z
    have hpu1 : p ∣ u₁.natAbs := (hp.dvd_mul.mp hp_u1v2).resolve_right hnot_v2
    exact hp.not_dvd_one ((Nat.dvd_gcd hpu1 hp_v1).trans (by rw [h1.gcd_eq_one]))

private lemma prod_ratHeight_le_of_sum_mul {q₁ q₂ : ℚ} {A₁ A₂ D : ℤ} {B : ℕ}
    (hD0 : D ≠ 0) (hsum : q₁ + q₂ = (A₁ : ℚ) / D) (hmul : q₁ * q₂ = (A₂ : ℚ) / D)
    (hA2_le : A₂.natAbs ≤ B) (hD_le : D.natAbs ≤ B)
    (hsq_le : A₁.natAbs ^ 2 + 4 * A₂.natAbs * D.natAbs ≤ B ^ 2) :
    ratHeight q₁ * ratHeight q₂ ≤ B := by
  set u₁ : ℤ := q₁.num
  set v₁ : ℕ := q₁.den
  set u₂ : ℤ := q₂.num
  set v₂ : ℕ := q₂.den
  have hv1_pos : 0 < v₁ := q₁.pos
  have hv2_pos : 0 < v₂ := q₂.pos
  have hv12_pos : 0 < v₁ * v₂ := Nat.mul_pos hv1_pos hv2_pos
  have hv1Q : (v₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
  have hv2Q : (v₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
  have hDQ : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD0
  have hsumZ : (u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)) * D = A₁ * ((v₁ * v₂ : ℕ) : ℤ) := by
    have hQ : (u₁ : ℚ) / v₁ + (u₂ : ℚ) / v₂ = (A₁ : ℚ) / D := by
      simpa [u₁, v₁, u₂, v₂, Rat.num_div_den] using hsum
    field_simp [hv1Q, hv2Q, hDQ] at hQ
    have hQ' : ((u₁ : ℚ) * v₂ + u₂ * v₁) * D = A₁ * (v₁ * v₂ : ℕ) := by
      push_cast; linarith
    exact_mod_cast hQ'
  have hmulZ : (u₁ * u₂) * D = A₂ * ((v₁ * v₂ : ℕ) : ℤ) := by
    have hQ : ((u₁ : ℚ) / v₁) * ((u₂ : ℚ) / v₂) = (A₂ : ℚ) / D := by
      simpa [u₁, v₁, u₂, v₂, Rat.num_div_den] using hmul
    field_simp [hv1Q, hv2Q, hDQ] at hQ
    have hQ' : ((u₁ : ℚ) * u₂) * D = A₂ * (v₁ * v₂ : ℕ) := by
      push_cast; linarith
    exact_mod_cast hQ'
  have hsumN : (u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)).natAbs * D.natAbs = A₁.natAbs * (v₁ * v₂) := by
    have h := congrArg Int.natAbs hsumZ
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hmulN : (u₁ * u₂).natAbs * D.natAbs = A₂.natAbs * (v₁ * v₂) := by
    have h := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hcop : Nat.Coprime (v₁ * v₂)
      (Nat.gcd (u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)).natAbs (u₁ * u₂).natAbs) :=
    coprime_prod_gcd_sum_mul q₁.reduced q₂.reduced
  have hdvd_v : v₁ * v₂ ∣ D.natAbs := by
    have hd1 : v₁ * v₂ ∣ (u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)).natAbs * D.natAbs :=
      ⟨A₁.natAbs, by rw [hsumN, mul_comm]⟩
    have hd2 : v₁ * v₂ ∣ (u₁ * u₂).natAbs * D.natAbs :=
      ⟨A₂.natAbs, by rw [hmulN, mul_comm]⟩
    have hd_gcd : v₁ * v₂ ∣
        Nat.gcd ((u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)).natAbs * D.natAbs)
                ((u₁ * u₂).natAbs * D.natAbs) := Nat.dvd_gcd hd1 hd2
    rw [Nat.gcd_mul_right] at hd_gcd
    exact hcop.dvd_of_dvd_mul_left hd_gcd
  obtain ⟨k, hk⟩ := hdvd_v
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, mul_zero] at hk
    exact (Int.natAbs_pos.mpr hD0).ne' hk
  have hv12_le : v₁ * v₂ ≤ B :=
    le_trans (Nat.le_mul_of_pos_right _ hk_pos |>.trans_eq hk.symm) hD_le
  have hA1_eq : A₁.natAbs = (u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)).natAbs * k := by
    have h : (u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)).natAbs * k * (v₁ * v₂) = A₁.natAbs * (v₁ * v₂) := by
      calc
        (u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)).natAbs * k * (v₁ * v₂)
            = (u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)).natAbs * (v₁ * v₂ * k) := by ring
        _ = (u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)).natAbs * D.natAbs := by rw [← hk]
        _ = A₁.natAbs * (v₁ * v₂) := hsumN
    exact (Nat.mul_right_cancel hv12_pos h).symm
  have hA2_eq : A₂.natAbs = (u₁ * u₂).natAbs * k := by
    have h : (u₁ * u₂).natAbs * k * (v₁ * v₂) = A₂.natAbs * (v₁ * v₂) := by
      calc
        (u₁ * u₂).natAbs * k * (v₁ * v₂) = (u₁ * u₂).natAbs * (v₁ * v₂ * k) := by ring
        _ = (u₁ * u₂).natAbs * D.natAbs := by rw [← hk]
        _ = A₂.natAbs * (v₁ * v₂) := hmulN
    exact (Nat.mul_right_cancel hv12_pos h).symm
  have hu12_le : u₁.natAbs * u₂.natAbs ≤ B := by
    have h1 : (u₁ * u₂).natAbs ≤ A₂.natAbs := by
      rw [hA2_eq]; exact Nat.le_mul_of_pos_right _ hk_pos
    simpa [Int.natAbs_mul] using le_trans h1 hA2_le
  have hsum_abs_le : (u₁ * (v₂ : ℤ) + u₂ * (v₁ : ℤ)).natAbs ≤ A₁.natAbs := by
    rw [hA1_eq]; exact Nat.le_mul_of_pos_right _ hk_pos
  have hcross_sq :
      (u₁.natAbs * v₂ + u₂.natAbs * v₁) ^ 2 ≤ A₁.natAbs ^ 2 + 4 * A₂.natAbs * D.natAbs := by
    set a : ℤ := u₁ * (v₂ : ℤ)
    set b : ℤ := u₂ * (v₁ : ℤ)
    have ha : a.natAbs = u₁.natAbs * v₂ := by simp [a, Int.natAbs_mul]
    have hb : b.natAbs = u₂.natAbs * v₁ := by simp [b, Int.natAbs_mul]
    have hab_nat : (a * b).natAbs = (u₁ * u₂).natAbs * (v₁ * v₂) := by
      simp [a, b, Int.natAbs_mul]; ring
    have hZ : ((a.natAbs + b.natAbs : ℕ) : ℤ) ^ 2 ≤
        ((a + b).natAbs : ℤ) ^ 2 + 4 * ((a * b).natAbs : ℤ) := by
      push_cast
      have hab_sq2 : |a + b| ^ 2 = (a + b) ^ 2 := sq_abs (a + b)
      have hab_mul2 : |a * b| = |a| * |b| := abs_mul a b
      have hneg : -(|a| * |b|) ≤ a * b := by
        simpa [abs_mul] using neg_le_of_abs_le (le_refl |a * b|)
      rw [hab_sq2, hab_mul2, show (|a| + |b|) ^ 2 = |a| ^ 2 + 2 * (|a| * |b|) + |b| ^ 2 by ring,
          sq_abs a, sq_abs b]
      linarith
    have hN : (a.natAbs + b.natAbs) ^ 2 ≤ (a + b).natAbs ^ 2 + 4 * (a * b).natAbs := by
      exact_mod_cast hZ
    have h1 : (a + b).natAbs ^ 2 ≤ A₁.natAbs ^ 2 := Nat.pow_le_pow_left hsum_abs_le 2
    have h2 : (a * b).natAbs ≤ A₂.natAbs * D.natAbs := by
      rw [hab_nat]
      exact Nat.mul_le_mul (by
        rw [hA2_eq]; exact Nat.le_mul_of_pos_right _ hk_pos)
        (Nat.le_mul_of_pos_right _ hk_pos |>.trans_eq hk.symm)
    rw [← ha, ← hb]
    nlinarith
  have hcross_le : u₁.natAbs * v₂ + u₂.natAbs * v₁ ≤ B := by
    have hsqB : (u₁.natAbs * v₂ + u₂.natAbs * v₁) ^ 2 ≤ B ^ 2 := le_trans hcross_sq hsq_le
    by_contra hlt
    exact absurd hsqB (not_le_of_gt (Nat.pow_lt_pow_left (Nat.lt_of_not_le hlt) two_ne_zero))
  have hu1v2_le : u₁.natAbs * v₂ ≤ B := le_trans (Nat.le_add_right _ _) hcross_le
  have hu2v1_le : u₂.natAbs * v₁ ≤ B := le_trans (Nat.le_add_left _ _) hcross_le
  dsimp only [ratHeight]
  rcases le_total u₁.natAbs v₁ with h1 | h1 <;> rcases le_total u₂.natAbs v₂ with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; exact hv12_le
  · rw [max_eq_right h1, max_eq_left h2, mul_comm]; exact hu2v1_le
  · rw [max_eq_left h1, max_eq_right h2]; exact hu1v2_le
  · rw [max_eq_left h1, max_eq_left h2]; exact hu12_le

private lemma add_mul_sub_x_formulas {n x₁ y₁ x₂ y₂ : ℚ} (hx : x₁ ≠ x₂)
    (h1 : y₁ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁) (h2 : y₂ ^ 2 = x₂ ^ 3 - n ^ 2 * x₂) :
    let x₃ := ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
    let x₄ := ((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
    x₃ + x₄ = 2 * (x₁ + x₂) * (x₁ * x₂ - n ^ 2) / (x₁ - x₂) ^ 2 ∧
      x₃ * x₄ = (x₁ * x₂ + n ^ 2) ^ 2 / (x₁ - x₂) ^ 2 := by
  intro x₃ x₄
  have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hx₃_eq : x₃ = ((x₁ + x₂) * (x₁ * x₂ - n ^ 2) - 2 * y₁ * y₂) / (x₁ - x₂) ^ 2 := by
    dsimp only [x₃]
    field_simp [hdiff]
    linear_combination h1 + h2
  have hx₄_eq : x₄ = ((x₁ + x₂) * (x₁ * x₂ - n ^ 2) + 2 * y₁ * y₂) / (x₁ - x₂) ^ 2 := by
    dsimp only [x₄]
    field_simp [hdiff]
    linear_combination h1 + h2
  constructor
  · rw [hx₃_eq, hx₄_eq]
    field_simp [hdiff]
    ring
  · rw [hx₃_eq, hx₄_eq]
    field_simp [hdiff]
    have h4 : 4 * y₁ ^ 2 * y₂ ^ 2 = 4 * (x₁ ^ 3 - n ^ 2 * x₁) * (x₂ ^ 3 - n ^ 2 * x₂) := by
      rw [h1, h2]
    linear_combination -h4

/-- Explicit integer constant for `H(P + Q) * H(P - Q) ≤ C * H(P)^2 * H(Q)^2`. -/
def paraHeightConst (n : ℤ) : ℕ :=
  max ((1 + n.natAbs ^ 2) ^ 2 + 4 * (1 + n.natAbs ^ 2) + 1) (6 * (1 + n.natAbs ^ 2) ^ 2)

lemma paraHeightConst_pos (n : ℤ) : 0 < paraHeightConst n := by
  have : 0 < (1 + n.natAbs ^ 2) ^ 2 + 4 * (1 + n.natAbs ^ 2) + 1 := by omega
  exact lt_of_lt_of_le this (le_max_left _ _)

theorem pointHeight_add_mul_sub_le {n : ℤ} (hn : n ≠ 0)
    (P Q : (En (n : ℚ)).toAffine.Point) :
    pointHeight (P + Q) * pointHeight (P - Q) ≤
      paraHeightConst n * pointHeight P ^ 2 * pointHeight Q ^ 2 := by
  have hC1 : (1 + n.natAbs ^ 2) ^ 2 + 4 * (1 + n.natAbs ^ 2) + 1 ≤ paraHeightConst n :=
    le_max_left _ _
  have hC2 : 6 * (1 + n.natAbs ^ 2) ^ 2 ≤ paraHeightConst n := le_max_right _ _
  have hC_pos : 1 ≤ paraHeightConst n := paraHeightConst_pos n
  rcases P with _ | ⟨x₁, y₁, h1⟩
  · change pointHeight (0 + Q) * pointHeight (0 - Q) ≤
      paraHeightConst n * pointHeight (0 : (En (n : ℚ)).toAffine.Point) ^ 2 * pointHeight Q ^ 2
    rw [zero_add, zero_sub, pointHeight_neg, pointHeight_zero, one_pow, mul_one, ← sq]
    exact Nat.le_mul_of_pos_left _ hC_pos
  rcases Q with _ | ⟨x₂, y₂, h2⟩
  · change pointHeight (.some x₁ y₁ h1 + 0) * pointHeight (.some x₁ y₁ h1 - 0) ≤
      paraHeightConst n * pointHeight (.some x₁ y₁ h1) ^ 2 *
        pointHeight (0 : (En (n : ℚ)).toAffine.Point) ^ 2
    rw [add_zero, sub_zero, pointHeight_zero, one_pow, mul_one, ← sq]
    exact Nat.le_mul_of_pos_left _ hC_pos
  by_cases hx : x₁ = x₂
  · subst hx
    have hP_ht : pointHeight (.some x₁ y₁ h1 : (En (n : ℚ)).toAffine.Point) = ratHeight x₁ := rfl
    have hQ_ht : pointHeight (.some x₁ y₂ h2 : (En (n : ℚ)).toAffine.Point) = ratHeight x₁ := rfl
    have e1 : y₁ ^ 2 = x₁ ^ 3 - (n : ℚ) ^ 2 * x₁ := (En_equation_iff (n : ℚ) x₁ y₁).mp h1.1
    have e2 : y₂ ^ 2 = x₁ ^ 3 - (n : ℚ) ^ 2 * x₁ := (En_equation_iff (n : ℚ) x₁ y₂).mp h2.1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e1.trans e2.symm) with rfl | hneg
    · have hPQ : (Affine.Point.some x₁ y₁ h2 : (En (n : ℚ)).toAffine.Point) = .some x₁ y₁ h1 := rfl
      rw [← hPQ, sub_self, pointHeight_zero, mul_one]
      have hdbl := doubling_height_upper_bound_nat hn (.some x₁ y₁ h2)
      refine le_trans hdbl ?_
      rw [show pointHeight (.some x₁ y₁ h2 : (En (n : ℚ)).toAffine.Point) ^ 4 =
          pointHeight (.some x₁ y₁ h2 : (En (n : ℚ)).toAffine.Point) ^ 2 *
            pointHeight (.some x₁ y₁ h2 : (En (n : ℚ)).toAffine.Point) ^ 2 by ring, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC1)
    · have hnegQ : (Affine.Point.some x₁ y₂ h2 : (En (n : ℚ)).toAffine.Point) =
          -.some x₁ y₁ h1 := by
        rw [WeierstrassCurve.Affine.Point.neg_some]
        have hy2_eq : y₂ = (En (n : ℚ)).toAffine.negY x₁ y₁ := by
          simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using
            (neg_eq_iff_eq_neg.mpr hneg).symm
        simp [hy2_eq]
      rw [hnegQ, add_neg_cancel, sub_neg_eq_add, pointHeight_zero, one_mul]
      have hdbl := doubling_height_upper_bound_nat hn (.some x₁ y₁ h1)
      refine le_trans hdbl ?_
      rw [pointHeight_neg]
      rw [show pointHeight (.some x₁ y₁ h1 : (En (n : ℚ)).toAffine.Point) ^ 4 =
          pointHeight (.some x₁ y₁ h1 : (En (n : ℚ)).toAffine.Point) ^ 2 *
            pointHeight (.some x₁ y₁ h1 : (En (n : ℚ)).toAffine.Point) ^ 2 by ring, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC1)
  · have e1 : y₁ ^ 2 = x₁ ^ 3 - (n : ℚ) ^ 2 * x₁ := (En_equation_iff (n : ℚ) x₁ y₁).mp h1.1
    have e2 : y₂ ^ 2 = x₂ ^ 3 - (n : ℚ) ^ 2 * x₂ := (En_equation_iff (n : ℚ) x₂ y₂).mp h2.1
    set x₃ := ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
    set x₄ := ((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
    have hx₃_eq : (En (n : ℚ)).toAffine.addX x₁ x₂ ((En (n : ℚ)).toAffine.slope x₁ x₂ y₁ y₂) =
        x₃ := by
      simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
            WeierstrassCurve.Affine.slope, hx, x₃]
    have hx₄_eq : (En (n : ℚ)).toAffine.addX x₁ x₂
        ((En (n : ℚ)).toAffine.slope x₁ x₂ y₁ ((En (n : ℚ)).toAffine.negY x₂ y₂)) = x₄ := by
      simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
            WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY, hx, x₄, sub_neg_eq_add]
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx,
        sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.add_of_X_ne hx]
    change ratHeight ((En (n : ℚ)).toAffine.addX x₁ x₂ ((En (n : ℚ)).toAffine.slope x₁ x₂ y₁ y₂)) *
        ratHeight ((En (n : ℚ)).toAffine.addX x₁ x₂
          ((En (n : ℚ)).toAffine.slope x₁ x₂ y₁ ((En (n : ℚ)).toAffine.negY x₂ y₂))) ≤
      paraHeightConst n * ratHeight x₁ ^ 2 * ratHeight x₂ ^ 2
    rw [hx₃_eq, hx₄_eq]
    obtain ⟨hsum_rat, hmul_rat⟩ := add_mul_sub_x_formulas hx e1 e2
    set r₁ : ℤ := x₁.num
    set s₁ : ℤ := (x₁.den : ℤ)
    set r₂ : ℤ := x₂.num
    set s₂ : ℤ := (x₂.den : ℤ)
    set M₁ : ℕ := ratHeight x₁
    set M₂ : ℕ := ratHeight x₂
    have hs1Q : (s₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr x₁.den_nz)
    have hs2Q : (s₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr x₂.den_nz)
    have hdiff_ne : r₁ * s₂ - r₂ * s₁ ≠ 0 := by
      intro h0
      apply hx
      have h0Q : (r₁ : ℚ) * (s₂ : ℚ) - (r₂ : ℚ) * (s₁ : ℚ) = 0 := by exact_mod_cast h0
      rw [← Rat.num_div_den x₁, ← Rat.num_div_den x₂]
      change (r₁ : ℚ) / s₁ = (r₂ : ℚ) / s₂
      field_simp [hs1Q, hs2Q]
      linarith
    set A₁ : ℤ := 2 * (r₁ * s₂ + r₂ * s₁) * (r₁ * r₂ - n ^ 2 * s₁ * s₂)
    set A₂ : ℤ := (r₁ * r₂ + n ^ 2 * s₁ * s₂) ^ 2
    set D : ℤ := (r₁ * s₂ - r₂ * s₁) ^ 2
    have hD0 : D ≠ 0 := pow_ne_zero 2 hdiff_ne
    have hsum_int : x₃ + x₄ = (A₁ : ℚ) / D := by
      rw [hsum_rat, ← Rat.num_div_den x₁, ← Rat.num_div_den x₂]
      change 2 * ((r₁ : ℚ) / s₁ + (r₂ : ℚ) / s₂) * ((r₁ : ℚ) / s₁ * ((r₂ : ℚ) / s₂) - (n : ℚ) ^ 2) /
          ((r₁ : ℚ) / s₁ - (r₂ : ℚ) / s₂) ^ 2 = (A₁ : ℚ) / D
      dsimp only [A₁, D]
      push_cast
      have hDQ : ((r₁ : ℚ) * s₂ - (r₂ : ℚ) * s₁) ^ 2 ≠ 0 := by exact_mod_cast hD0
      field_simp [hs1Q, hs2Q, hDQ]
    have hmul_int : x₃ * x₄ = (A₂ : ℚ) / D := by
      rw [hmul_rat, ← Rat.num_div_den x₁, ← Rat.num_div_den x₂]
      change ((r₁ : ℚ) / s₁ * ((r₂ : ℚ) / s₂) + (n : ℚ) ^ 2) ^ 2 /
          ((r₁ : ℚ) / s₁ - (r₂ : ℚ) / s₂) ^ 2 = (A₂ : ℚ) / D
      dsimp only [A₂, D]
      push_cast
      have hDQ : ((r₁ : ℚ) * s₂ - (r₂ : ℚ) * s₁) ^ 2 ≠ 0 := by exact_mod_cast hD0
      field_simp [hs1Q, hs2Q, hDQ]
    set B : ℕ := 6 * (1 + n.natAbs ^ 2) ^ 2 * M₁ ^ 2 * M₂ ^ 2
    have hr1_le : r₁.natAbs ≤ M₁ := natAbs_num_le_ratHeight x₁
    have hs1_le : x₁.den ≤ M₁ := den_le_ratHeight x₁
    have hr2_le : r₂.natAbs ≤ M₂ := natAbs_num_le_ratHeight x₂
    have hs2_le : x₂.den ≤ M₂ := den_le_ratHeight x₂
    have hlin1 : (r₁ * s₂ + r₂ * s₁).natAbs ≤ 2 * M₁ * M₂ := by
      have htri := Int.natAbs_add_le (r₁ * s₂) (r₂ * s₁)
      simp only [Int.natAbs_mul, s₁, s₂, Int.natAbs_natCast] at htri
      nlinarith
    have hlin2 : (r₁ * r₂ - n ^ 2 * s₁ * s₂).natAbs ≤ (1 + n.natAbs ^ 2) * M₁ * M₂ := by
      have htri := Int.natAbs_sub_le (r₁ * r₂) (n ^ 2 * s₁ * s₂)
      simp only [Int.natAbs_mul, Int.natAbs_pow, s₁, s₂, Int.natAbs_natCast] at htri
      have hm1 : r₁.natAbs * r₂.natAbs ≤ M₁ * M₂ := Nat.mul_le_mul hr1_le hr2_le
      have hm2 : x₁.den * x₂.den ≤ M₁ * M₂ := Nat.mul_le_mul hs1_le hs2_le
      nlinarith
    have hlin2p : (r₁ * r₂ + n ^ 2 * s₁ * s₂).natAbs ≤ (1 + n.natAbs ^ 2) * M₁ * M₂ := by
      have htri := Int.natAbs_add_le (r₁ * r₂) (n ^ 2 * s₁ * s₂)
      simp only [Int.natAbs_mul, Int.natAbs_pow, s₁, s₂, Int.natAbs_natCast] at htri
      have hm1 : r₁.natAbs * r₂.natAbs ≤ M₁ * M₂ := Nat.mul_le_mul hr1_le hr2_le
      have hm2 : x₁.den * x₂.den ≤ M₁ * M₂ := Nat.mul_le_mul hs1_le hs2_le
      nlinarith
    have hA1_le : A₁.natAbs ≤ 4 * (1 + n.natAbs ^ 2) * M₁ ^ 2 * M₂ ^ 2 := by
      have hA1_nat : A₁.natAbs = 2 * (r₁ * s₂ + r₂ * s₁).natAbs * (r₁ * r₂ - n ^ 2 * s₁ * s₂).natAbs := by
        dsimp only [A₁]
        simp only [Int.natAbs_mul]
        norm_num
      rw [hA1_nat]
      calc
        2 * (r₁ * s₂ + r₂ * s₁).natAbs * (r₁ * r₂ - n ^ 2 * s₁ * s₂).natAbs
            ≤ 2 * (2 * M₁ * M₂) * ((1 + n.natAbs ^ 2) * M₁ * M₂) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 2 hlin1) hlin2
        _ = 4 * (1 + n.natAbs ^ 2) * M₁ ^ 2 * M₂ ^ 2 := by ring
    have hA2_sq : A₂.natAbs ≤ (1 + n.natAbs ^ 2) ^ 2 * M₁ ^ 2 * M₂ ^ 2 := by
      have hA2_nat : A₂.natAbs = (r₁ * r₂ + n ^ 2 * s₁ * s₂).natAbs ^ 2 := by
        simp only [A₂, Int.natAbs_pow]
      rw [hA2_nat]
      calc
        (r₁ * r₂ + n ^ 2 * s₁ * s₂).natAbs ^ 2 ≤ ((1 + n.natAbs ^ 2) * M₁ * M₂) ^ 2 :=
            Nat.pow_le_pow_left hlin2p 2
        _ = (1 + n.natAbs ^ 2) ^ 2 * M₁ ^ 2 * M₂ ^ 2 := by ring
    have hD_sq : D.natAbs ≤ 4 * M₁ ^ 2 * M₂ ^ 2 := by
      have hdiff_le : (r₁ * s₂ - r₂ * s₁).natAbs ≤ 2 * M₁ * M₂ := by
        have htri := Int.natAbs_sub_le (r₁ * s₂) (r₂ * s₁)
        simp only [Int.natAbs_mul, s₁, s₂, Int.natAbs_natCast] at htri
        nlinarith
      have hD_nat : D.natAbs = (r₁ * s₂ - r₂ * s₁).natAbs ^ 2 := by
        simp only [D, Int.natAbs_pow]
      rw [hD_nat]
      calc
        (r₁ * s₂ - r₂ * s₁).natAbs ^ 2 ≤ (2 * M₁ * M₂) ^ 2 := Nat.pow_le_pow_left hdiff_le 2
        _ = 4 * M₁ ^ 2 * M₂ ^ 2 := by ring
    have h1n_ge : 1 ≤ 1 + n.natAbs ^ 2 := by omega
    have hA2_le_B : A₂.natAbs ≤ B := by
      calc
        A₂.natAbs ≤ 1 * ((1 + n.natAbs ^ 2) ^ 2 * M₁ ^ 2 * M₂ ^ 2) := by simpa using hA2_sq
        _ ≤ 6 * ((1 + n.natAbs ^ 2) ^ 2 * M₁ ^ 2 * M₂ ^ 2) := Nat.mul_le_mul_right _ (by omega)
        _ = B := by dsimp only [B]; ring
    have hD_le_B : D.natAbs ≤ B := by
      have h1n_sq : 1 ≤ (1 + n.natAbs ^ 2) ^ 2 := Nat.one_le_pow 2 _ h1n_ge
      calc
        D.natAbs ≤ 1 * (4 * M₁ ^ 2 * M₂ ^ 2) := by simpa using hD_sq
        _ ≤ (1 + n.natAbs ^ 2) ^ 2 * (6 * M₁ ^ 2 * M₂ ^ 2) :=
            Nat.mul_le_mul h1n_sq (Nat.mul_le_mul_right _ (by omega))
        _ = B := by dsimp only [B]; ring
    have hsq_le_B : A₁.natAbs ^ 2 + 4 * A₂.natAbs * D.natAbs ≤ B ^ 2 := by
      have h1 : A₁.natAbs ^ 2 ≤ 16 * (1 + n.natAbs ^ 2) ^ 2 * M₁ ^ 4 * M₂ ^ 4 := by
        calc
          A₁.natAbs ^ 2 ≤ (4 * (1 + n.natAbs ^ 2) * M₁ ^ 2 * M₂ ^ 2) ^ 2 :=
              Nat.pow_le_pow_left hA1_le 2
          _ = 16 * (1 + n.natAbs ^ 2) ^ 2 * M₁ ^ 4 * M₂ ^ 4 := by ring
      have h2 : 4 * A₂.natAbs * D.natAbs ≤ 16 * (1 + n.natAbs ^ 2) ^ 2 * M₁ ^ 4 * M₂ ^ 4 := by
        calc
          4 * A₂.natAbs * D.natAbs
              ≤ 4 * ((1 + n.natAbs ^ 2) ^ 2 * M₁ ^ 2 * M₂ ^ 2) * (4 * M₁ ^ 2 * M₂ ^ 2) := by
                  exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hA2_sq) hD_sq
          _ = 16 * (1 + n.natAbs ^ 2) ^ 2 * M₁ ^ 4 * M₂ ^ 4 := by ring
      have h3 : (1 + n.natAbs ^ 2) ^ 2 ≤ (1 + n.natAbs ^ 2) ^ 4 := by
        have hsq_ge : 1 ≤ (1 + n.natAbs ^ 2) ^ 2 := Nat.one_le_pow 2 _ h1n_ge
        calc
          (1 + n.natAbs ^ 2) ^ 2 = 1 * (1 + n.natAbs ^ 2) ^ 2 := (one_mul _).symm
          _ ≤ (1 + n.natAbs ^ 2) ^ 2 * (1 + n.natAbs ^ 2) ^ 2 := Nat.mul_le_mul_right _ hsq_ge
          _ = (1 + n.natAbs ^ 2) ^ 4 := by ring
      dsimp only [B]
      calc
        A₁.natAbs ^ 2 + 4 * A₂.natAbs * D.natAbs
            ≤ 32 * (1 + n.natAbs ^ 2) ^ 2 * M₁ ^ 4 * M₂ ^ 4 := by linarith
        _ ≤ 36 * (1 + n.natAbs ^ 2) ^ 4 * M₁ ^ 4 * M₂ ^ 4 := by nlinarith
        _ = (6 * (1 + n.natAbs ^ 2) ^ 2 * M₁ ^ 2 * M₂ ^ 2) ^ 2 := by ring
    have hprod_le : ratHeight x₃ * ratHeight x₄ ≤ 6 * (1 + n.natAbs ^ 2) ^ 2 * M₁ ^ 2 * M₂ ^ 2 :=
      prod_ratHeight_le_of_sum_mul hD0 hsum_int hmul_int hA2_le_B hD_le_B hsq_le_B
    show ratHeight x₃ * ratHeight x₄ ≤ paraHeightConst n * M₁ ^ 2 * M₂ ^ 2
    exact le_trans hprod_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC2))

/-- **Naive-height parallelogram inequality (up to `O(1)`)**:
`|h(P + Q) + h(P - Q) - 2 h(P) - 2 h(Q)| ≤ C` uniformly for all `P, Q : E_n(ℚ)`. -/
theorem abs_logHeight_parallelogram {n : ℤ} (hn : n ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q : (En (n : ℚ)).toAffine.Point,
      |logHeight n (P + Q) + logHeight n (P - Q) - 2 * logHeight n P - 2 * logHeight n Q| ≤ C := by
  set C1 : ℝ := Real.log (paraHeightConst n : ℝ)
  have hC1_nonneg : 0 ≤ C1 := by
    exact Real.log_nonneg (by exact_mod_cast paraHeightConst_pos n)
  have hupper : ∀ X Y : (En (n : ℚ)).toAffine.Point,
      logHeight n (X + Y) + logHeight n (X - Y) ≤ 2 * logHeight n X + 2 * logHeight n Y + C1 := by
    intro X Y
    have hprodN : pointHeight (X + Y) * pointHeight (X - Y) ≤
        paraHeightConst n * pointHeight X ^ 2 * pointHeight Y ^ 2 :=
      pointHeight_add_mul_sub_le hn X Y
    have hprodR : (pointHeight (X + Y) : ℝ) * (pointHeight (X - Y) : ℝ) ≤
        (paraHeightConst n : ℝ) * (pointHeight X : ℝ) ^ 2 * (pointHeight Y : ℝ) ^ 2 := by
      exact_mod_cast hprodN
    have hp1 : (0 : ℝ) < pointHeight (X + Y) := by exact_mod_cast pointHeight_pos _
    have hp2 : (0 : ℝ) < pointHeight (X - Y) := by exact_mod_cast pointHeight_pos _
    have hpc : (0 : ℝ) < paraHeightConst n := by exact_mod_cast paraHeightConst_pos n
    have hpX : (0 : ℝ) < pointHeight X := by exact_mod_cast pointHeight_pos _
    have hpY : (0 : ℝ) < pointHeight Y := by exact_mod_cast pointHeight_pos _
    have hlog := Real.log_le_log (mul_pos hp1 hp2) hprodR
    rw [Real.log_mul hp1.ne' hp2.ne',
        Real.log_mul (mul_pos hpc (pow_pos hpX 2)).ne' (pow_pos hpY 2).ne',
        Real.log_mul hpc.ne' (pow_pos hpX 2).ne',
        Real.log_pow, Real.log_pow] at hlog
    simp only [logHeight_eq]
    norm_num at hlog
    linarith
  set D : ℝ := doubleHeightBound n
  have hD_nonneg : 0 ≤ D := doubleHeightBound_nonneg n
  refine ⟨max C1 (C1 / 2 + D), le_max_iff.mpr (Or.inl hC1_nonneg), fun P Q => ?_⟩
  have hu1 := hupper P Q
  have hu2 := hupper (P + Q) (P - Q)
  have h2P : (P + Q) + (P - Q) = P + P := by abel
  have h2Q : (P + Q) - (P - Q) = Q + Q := by abel
  rw [h2P, h2Q] at hu2
  have hdblP := (abs_sub_le_iff.mp (abs_logHeight_double_sub_four_mul_bound hn P)).2
  have hdblQ := (abs_sub_le_iff.mp (abs_logHeight_double_sub_four_mul_bound hn Q)).2
  rw [abs_le]
  constructor
  · have hlow : 2 * logHeight n P + 2 * logHeight n Q ≤
        logHeight n (P + Q) + logHeight n (P - Q) + (C1 / 2 + D) := by linarith
    have : -(max C1 (C1 / 2 + D)) ≤ -(C1 / 2 + D) := neg_le_neg (le_max_right _ _)
    linarith
  · have : C1 ≤ max C1 (C1 / 2 + D) := le_max_left _ _
    linarith

end NaiveParallelogram

section NeronTateParallelogramAndPairing

/-- **Exact Néron–Tate Parallelogram Law**:
`ĥ(P + Q) + ĥ(P - Q) = 2 * ĥ(P) + 2 * ĥ(Q)` for all `P, Q : E_n(ℚ)`. -/
theorem canonicalHeight_parallelogram {n : ℤ} (hn : n ≠ 0)
    (P Q : (En (n : ℚ)).toAffine.Point) :
    canonicalHeight n (P + Q) + canonicalHeight n (P - Q) =
      2 * canonicalHeight n P + 2 * canonicalHeight n Q := by
  obtain ⟨C, hC_nonneg, hpara⟩ := abs_logHeight_parallelogram hn
  let f : ℕ → ℝ := fun k =>
    hSeq n (P + Q) k + hSeq n (P - Q) k - 2 * hSeq n P k - 2 * hSeq n Q k
  have hf_bound : ∀ k : ℕ, dist (f k) 0 ≤ C * (4 : ℝ)⁻¹ ^ k := by
    intro k
    have hp := hpara ((2 ^ k) • P) ((2 ^ k) • Q)
    have hsm1 : (2 ^ k) • P + (2 ^ k) • Q = (2 ^ k) • (P + Q) := (smul_add (2 ^ k) P Q).symm
    have hsm2 : (2 ^ k) • P - (2 ^ k) • Q = (2 ^ k) • (P - Q) := by
      rw [sub_eq_iff_eq_add]
      exact (congrArg ((2 ^ k) • ·) (sub_add_cancel P Q)).symm.trans
        (smul_add (2 ^ k) (P - Q) Q)
    rw [hsm1, hsm2] at hp
    have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have hf_eq : f k =
        (logHeight n ((2 ^ k) • (P + Q)) + logHeight n ((2 ^ k) • (P - Q)) -
          2 * logHeight n ((2 ^ k) • P) - 2 * logHeight n ((2 ^ k) • Q)) / (4 : ℝ) ^ k := by
      simp only [f, hSeq]
      ring
    rw [dist_zero_right, Real.norm_eq_abs, hf_eq, abs_div, abs_of_pos h4k_pos, div_eq_mul_inv,
        inv_pow]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have hf_zero : Filter.Tendsto f Filter.atTop (𝓝 0) := by
    have hlim_bound : Filter.Tendsto (fun k : ℕ => C * (4 : ℝ)⁻¹ ^ k) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
        (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul C
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_bound
      (fun k => norm_nonneg _) ?_
    intro k
    simpa [Real.norm_eq_abs, dist_zero_right] using hf_bound k
  have hf_lim : Filter.Tendsto f Filter.atTop
      (𝓝 (canonicalHeight n (P + Q) + canonicalHeight n (P - Q) -
        2 * canonicalHeight n P - 2 * canonicalHeight n Q)) := by
    exact (((tendsto_hSeq hn (P + Q)).add (tendsto_hSeq hn (P - Q))).sub
      ((tendsto_hSeq hn P).const_mul 2)).sub ((tendsto_hSeq hn Q).const_mul 2)
  have heq : canonicalHeight n (P + Q) + canonicalHeight n (P - Q) -
      2 * canonicalHeight n P - 2 * canonicalHeight n Q = 0 :=
    tendsto_nhds_unique hf_lim hf_zero
  linarith

/-- **Néron–Tate height pairing** `⟨P, Q⟩ = (ĥ(P + Q) - ĥ(P) - ĥ(Q)) / 2`. -/
noncomputable def heightPairing (n : ℤ) (P Q : (En (n : ℚ)).toAffine.Point) : ℝ :=
  (canonicalHeight n (P + Q) - canonicalHeight n P - canonicalHeight n Q) / 2

theorem heightPairing_symm (n : ℤ) (P Q : (En (n : ℚ)).toAffine.Point) :
    heightPairing n P Q = heightPairing n Q P := by
  simp only [heightPairing, add_comm]
  ring

theorem heightPairing_self {n : ℤ} (hn : n ≠ 0) (P : (En (n : ℚ)).toAffine.Point) :
    heightPairing n P P = canonicalHeight n P := by
  simp only [heightPairing, canonicalHeight_double hn]
  ring

@[simp]
theorem heightPairing_zero_left (n : ℤ) (Q : (En (n : ℚ)).toAffine.Point) :
    heightPairing n 0 Q = 0 := by
  simp [heightPairing]

@[simp]
theorem heightPairing_zero_right (n : ℤ) (P : (En (n : ℚ)).toAffine.Point) :
    heightPairing n P 0 = 0 := by
  simp [heightPairing]

/-- **Bilinearity (left additivity)** of the Néron–Tate height pairing:
`⟨P + R, Q⟩ = ⟨P, Q⟩ + ⟨R, Q⟩`. -/
theorem heightPairing_add_left {n : ℤ} (hn : n ≠ 0)
    (P R Q : (En (n : ℚ)).toAffine.Point) :
    heightPairing n (P + R) Q = heightPairing n P Q + heightPairing n R Q := by
  have h1 := canonicalHeight_parallelogram hn (P + R) Q
  have h2 := canonicalHeight_parallelogram hn (P + Q) R
  have h3 := canonicalHeight_parallelogram hn P (R - Q)
  have h4 := canonicalHeight_parallelogram hn R Q
  have ha1 : P + R + Q = P + Q + R := by abel
  have ha2 : P + Q - R = P - (R - Q) := by abel
  have ha3 : P + R - Q = P + (R - Q) := by abel
  rw [ha1, ha3] at h1
  rw [ha2] at h2
  simp only [heightPairing]
  rw [ha1]
  linarith

/-- **Bilinearity (right additivity)** of the Néron–Tate height pairing. -/
theorem heightPairing_add_right {n : ℤ} (hn : n ≠ 0)
    (P Q R : (En (n : ℚ)).toAffine.Point) :
    heightPairing n P (Q + R) = heightPairing n P Q + heightPairing n P R := by
  rw [heightPairing_symm, heightPairing_add_left hn, heightPairing_symm n Q P,
      heightPairing_symm n R P]

theorem heightPairing_neg_left {n : ℤ} (hn : n ≠ 0)
    (P Q : (En (n : ℚ)).toAffine.Point) :
    heightPairing n (-P) Q = -heightPairing n P Q := by
  have h := heightPairing_add_left hn P (-P) Q
  rw [add_neg_cancel, heightPairing_zero_left] at h
  linarith

theorem heightPairing_neg_right {n : ℤ} (hn : n ≠ 0)
    (P Q : (En (n : ℚ)).toAffine.Point) :
    heightPairing n P (-Q) = -heightPairing n P Q := by
  rw [heightPairing_symm, heightPairing_neg_left hn, heightPairing_symm]

/-- **BSD Regulator Matrix Determinant** for a tuple of rational points `Ps : Fin r → E_n(ℚ)`:
`R(P_1, ..., P_r) = det (⟨P_i, P_j⟩)_{1 ≤ i, j ≤ r}`. -/
noncomputable def bsdRegulator (n : ℤ) {r : ℕ}
    (Ps : Fin r → (En (n : ℚ)).toAffine.Point) : ℝ :=
  Matrix.det (Matrix.of fun i j => heightPairing n (Ps i) (Ps j))

@[simp]
theorem bsdRegulator_zero (n : ℤ) (Ps : Fin 0 → (En (n : ℚ)).toAffine.Point) :
    bsdRegulator n Ps = 1 :=
  Matrix.det_fin_zero

theorem bsdRegulator_one (n : ℤ) (P : (En (n : ℚ)).toAffine.Point) :
    bsdRegulator n ![P] = heightPairing n P P := by
  rw [bsdRegulator, Matrix.det_fin_one]
  rfl

end NeronTateParallelogramAndPairing

end Bsd389a1
