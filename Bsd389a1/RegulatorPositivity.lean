import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic
import Bsd389a1.HeightPairingAndRegulator

/-!
# Positive-Definiteness of the Néron–Tate Pairing & Strict Positivity of `bsdRegulator`

Building directly on `Bsd389a1.CanonicalHeight` and `Bsd389a1.HeightPairingAndRegulator`,
we prove:

1. Quadratic scaling (`heightPairing_zsmul_left`, `heightPairing_zsmul_right`,
   `canonicalHeight_zsmul`, `canonicalHeight_sum`).
2. Cauchy–Schwarz (`heightPairing_sq_le`): `⟨P, Q⟩^2 ≤ ĥ(P) * ĥ(Q)`.
3. Positive-definiteness (`heightMatrix_posDef`): for any `ℤ`-linearly independent
   tuple `Ps : Fin r → E_n(ℚ)` (`n ≠ 0`), `heightMatrix n Ps` is positive definite
   (combining `ℚ`-density with Dirichlet's simultaneous approximation theorem and
   Northcott finiteness `northcott_en` + `canonicalHeight_eq_zero_iff_torsion`).
4. Strict positivity of the BSD regulator (`bsdRegulator_pos`): `0 < bsdRegulator n Ps`.
-/

namespace Bsd389a1

open WeierstrassCurve Matrix

section QuadraticScalingAndCauchySchwarz

lemma heightPairing_nsmul_left {n : ℤ} (hn : n ≠ 0) (m : ℕ)
    (P Q : (En (n : ℚ)).toAffine.Point) :
    heightPairing n (m • P) Q = (m : ℝ) * heightPairing n P Q := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [succ_nsmul, heightPairing_add_left hn, ih]
      push_cast
      ring

theorem heightPairing_zsmul_left {n : ℤ} (hn : n ≠ 0) (k : ℤ)
    (P Q : (En (n : ℚ)).toAffine.Point) :
    heightPairing n (k • P) Q = (k : ℝ) * heightPairing n P Q := by
  cases k with
  | ofNat m => simpa using heightPairing_nsmul_left hn m P Q
  | negSucc m =>
      rw [negSucc_zsmul, heightPairing_neg_left hn, heightPairing_nsmul_left hn]
      push_cast
      ring

theorem heightPairing_zsmul_right {n : ℤ} (hn : n ≠ 0) (k : ℤ)
    (P Q : (En (n : ℚ)).toAffine.Point) :
    heightPairing n P (k • Q) = (k : ℝ) * heightPairing n P Q := by
  rw [heightPairing_symm, heightPairing_zsmul_left hn, heightPairing_symm]

theorem canonicalHeight_zsmul {n : ℤ} (hn : n ≠ 0) (k : ℤ)
    (P : (En (n : ℚ)).toAffine.Point) :
    canonicalHeight n (k • P) = (k : ℝ) ^ 2 * canonicalHeight n P := by
  rw [← heightPairing_self hn (k • P), heightPairing_zsmul_left hn,
      heightPairing_zsmul_right hn, heightPairing_self hn]
  ring

lemma heightPairing_sum_left {n : ℤ} (hn : n ≠ 0) {r : ℕ}
    (c : Fin r → ℤ) (Ps : Fin r → (En (n : ℚ)).toAffine.Point)
    (Q : (En (n : ℚ)).toAffine.Point) :
    heightPairing n (∑ i, c i • Ps i) Q = ∑ i, (c i : ℝ) * heightPairing n (Ps i) Q := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, heightPairing_add_left hn,
          heightPairing_zsmul_left hn, ih (fun i => c i.succ) (fun i => Ps i.succ)]

lemma heightPairing_sum_right {n : ℤ} (hn : n ≠ 0) {r : ℕ}
    (P : (En (n : ℚ)).toAffine.Point) (c : Fin r → ℤ)
    (Ps : Fin r → (En (n : ℚ)).toAffine.Point) :
    heightPairing n P (∑ j, c j • Ps j) = ∑ j, (c j : ℝ) * heightPairing n P (Ps j) := by
  rw [heightPairing_symm, heightPairing_sum_left hn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [heightPairing_symm]

/-- Finite linear-combination expansion of the Néron–Tate canonical height. -/
theorem canonicalHeight_sum {n : ℤ} (hn : n ≠ 0) {r : ℕ}
    (c : Fin r → ℤ) (Ps : Fin r → (En (n : ℚ)).toAffine.Point) :
    canonicalHeight n (∑ i, c i • Ps i) =
      ∑ i, ∑ j, (c i : ℝ) * (c j : ℝ) * heightPairing n (Ps i) (Ps j) := by
  rw [← heightPairing_self hn (∑ i, c i • Ps i), heightPairing_sum_left hn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [heightPairing_sum_right hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Cauchy–Schwarz inequality** for the Néron–Tate height pairing:
`⟨P, Q⟩^2 ≤ ĥ(P) * ĥ(Q)` for all `P, Q : E_n(ℚ)`. -/
theorem heightPairing_sq_le {n : ℤ} (hn : n ≠ 0)
    (P Q : (En (n : ℚ)).toAffine.Point) :
    heightPairing n P Q ^ 2 ≤ canonicalHeight n P * canonicalHeight n Q := by
  set u : ℝ := canonicalHeight n P
  set v : ℝ := heightPairing n P Q
  set w : ℝ := canonicalHeight n Q
  have hquad : ∀ a b : ℤ, 0 ≤ (a : ℝ) ^ 2 * u + 2 * (a : ℝ) * (b : ℝ) * v + (b : ℝ) ^ 2 * w := by
    intro a b
    have hnn := canonicalHeight_nonneg hn (a • P + b • Q)
    have hexp : canonicalHeight n (a • P + b • Q) =
        (a : ℝ) ^ 2 * u + 2 * (a : ℝ) * (b : ℝ) * v + (b : ℝ) ^ 2 * w := by
      have h1 : canonicalHeight n (a • P + b • Q) =
          heightPairing n (a • P + b • Q) (a • P + b • Q) := (heightPairing_self hn _).symm
      rw [h1]
      simp only [heightPairing_add_left hn, heightPairing_add_right hn,
          heightPairing_zsmul_left hn, heightPairing_zsmul_right hn,
          heightPairing_self hn, heightPairing_symm n Q P]
      dsimp only [u, v, w]
      ring
    linarith
  by_cases hu0 : u = 0
  · have hv0 : v = 0 := by
      by_contra hv_ne
      obtain ⟨k, hk⟩ := exists_nat_gt (w / (2 * |v|))
      have hv_pos : 0 < |v| := abs_pos.mpr hv_ne
      rcases lt_or_gt_of_ne hv_ne with hv_neg | hv_pos0
      · have hq := hquad (k : ℤ) 1
        rw [hu0] at hq
        have hlt : (k : ℝ) * (-2 * v) > w := by
          have hk' : (k : ℝ) > w / (-2 * v) := by
            simpa [abs_of_neg hv_neg, mul_neg] using hk
          exact (div_lt_iff₀ (by linarith)).mp hk'
        push_cast at hq
        linarith
      · have hq := hquad (-(k : ℤ)) 1
        rw [hu0] at hq
        have hlt : (k : ℝ) * (2 * v) > w := by
          have hk' : (k : ℝ) > w / (2 * v) := by
            simpa [abs_of_pos hv_pos0] using hk
          exact (div_lt_iff₀ (by linarith)).mp hk'
        push_cast at hq
        linarith
    simp [hu0, hv0]
  · have hu_pos : 0 < u := lt_of_le_of_ne (canonicalHeight_nonneg hn P) (Ne.symm hu0)
    by_contra hlt
    have hdiff_pos : 0 < v ^ 2 - u * w := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (u ^ 2 / (v ^ 2 - u * w))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have h0 : 0 ≤ u ^ 2 / (v ^ 2 - u * w) := div_nonneg (sq_nonneg u) hdiff_pos.le
      exact lt_of_le_of_lt h0 hN
    set m : ℤ := Int.floor ((N : ℝ) * (-v / u))
    have hm1 : (m : ℝ) ≤ (N : ℝ) * (-v / u) := Int.floor_le _
    have hm2 : (N : ℝ) * (-v / u) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hlin_bd : |(m : ℝ) * u + (N : ℝ) * v| ≤ u := by
      rw [abs_le]
      constructor
      · have h1 : (N : ℝ) * (-v / u) * u - u < (m : ℝ) * u := by
          have := mul_lt_mul_of_pos_right hm2 hu_pos
          linarith
        have h2 : (N : ℝ) * (-v / u) * u = -(N : ℝ) * v := by
          field_simp [hu_pos.ne']
        linarith
      · have h1 : (m : ℝ) * u ≤ (N : ℝ) * (-v / u) * u := mul_le_mul_of_nonneg_right hm1 hu_pos.le
        have h2 : (N : ℝ) * (-v / u) * u = -(N : ℝ) * v := by
          field_simp [hu_pos.ne']
        linarith
    have hsq_bd : ((m : ℝ) * u + (N : ℝ) * v) ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs ((m : ℝ) * u + (N : ℝ) * v)]
      exact pow_le_pow_left₀ (abs_nonneg _) hlin_bd 2
    have hq := hquad m (N : ℤ)
    have hq' : 0 ≤ ((m : ℝ) * u + (N : ℝ) * v) ^ 2 + (N : ℝ) ^ 2 * (u * w - v ^ 2) := by
      have hid : ((m : ℝ) * u + (N : ℝ) * v) ^ 2 + (N : ℝ) ^ 2 * (u * w - v ^ 2) =
          u * ((m : ℝ) ^ 2 * u + 2 * (m : ℝ) * ((N : ℤ) : ℝ) * v + ((N : ℤ) : ℝ) ^ 2 * w) := by
        push_cast; ring
      rw [hid]
      exact mul_nonneg hu_pos.le hq
    have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by
      have hN_nat : 1 ≤ N := by
        by_contra h0
        have : N = 0 := by omega
        rw [this, Nat.cast_zero] at hN_pos
        exact lt_irrefl 0 hN_pos
      exact_mod_cast hN_nat
    have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hbig : u ^ 2 < (N : ℝ) ^ 2 * (v ^ 2 - u * w) := by
      have h1 : u ^ 2 < (N : ℝ) * (v ^ 2 - u * w) := (div_lt_iff₀ hdiff_pos).mp hN
      have h2 : (N : ℝ) * (v ^ 2 - u * w) ≤ (N : ℝ) ^ 2 * (v ^ 2 - u * w) :=
        mul_le_mul_of_nonneg_right hN_le_sq hdiff_pos.le
      linarith
    linarith

end QuadraticScalingAndCauchySchwarz

section RegulatorPositivity

/-- The `r × r` Néron–Tate height pairing matrix of a tuple `Ps : Fin r → E_n(ℚ)`. -/
noncomputable def heightMatrix (n : ℤ) {r : ℕ}
    (Ps : Fin r → (En (n : ℚ)).toAffine.Point) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => heightPairing n (Ps i) (Ps j)

lemma heightMatrix_isHermitian (n : ℤ) {r : ℕ}
    (Ps : Fin r → (En (n : ℚ)).toAffine.Point) :
    (heightMatrix n Ps).IsHermitian := by
  ext i j
  simp [heightMatrix, heightPairing_symm]

private lemma quadForm_eq_height_of_int {n : ℤ} (hn : n ≠ 0) {r : ℕ}
    (Ps : Fin r → (En (n : ℚ)).toAffine.Point) (c : Fin r → ℤ) :
    (fun i => (c i : ℝ)) ⬝ᵥ (heightMatrix n Ps *ᵥ (fun i => (c i : ℝ))) =
      canonicalHeight n (∑ i, c i • Ps i) := by
  rw [canonicalHeight_sum hn]
  simp only [dotProduct, Matrix.mulVec, heightMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma quadForm_diff_bound {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) (u w : Fin r → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hdiff : ∀ i, |u i - w i| ≤ ε) :
    |u ⬝ᵥ (H *ᵥ u) - w ⬝ᵥ (H *ᵥ w)| ≤
      (∑ i, ∑ j, |H i j|) * (ε ^ 2 + 2 * ε * (∑ j, |w j|)) := by
  have hexp : u ⬝ᵥ (H *ᵥ u) - w ⬝ᵥ (H *ᵥ w) =
      ∑ i, ∑ j, H i j * ((u i - w i) * (u j - w j) + w i * (u j - w j) + (u i - w i) * w j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexp]
  have hterm : ∀ i j : Fin r,
      |H i j * ((u i - w i) * (u j - w j) + w i * (u j - w j) + (u i - w i) * w j)| ≤
        |H i j| * (ε ^ 2 + 2 * ε * (∑ k : Fin r, |w k|)) := by
    intro i j
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : |(u i - w i) * (u j - w j)| ≤ ε ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (hdiff i) (hdiff j) (abs_nonneg _) hε
    have h2 : |w i * (u j - w j)| ≤ |w i| * ε := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hdiff j) (abs_nonneg _)
    have h3 : |(u i - w i) * w j| ≤ ε * |w j| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hdiff i) (abs_nonneg _)
    have htri1 := abs_add_le ((u i - w i) * (u j - w j) + w i * (u j - w j)) ((u i - w i) * w j)
    have htri2 := abs_add_le ((u i - w i) * (u j - w j)) (w i * (u j - w j))
    have hi : |w i| ≤ ∑ k : Fin r, |w k| :=
      Finset.single_le_sum (f := fun k => |w k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
    have hj : |w j| ≤ ∑ k : Fin r, |w k| :=
      Finset.single_le_sum (f := fun k => |w k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have hsum_w : ε * (|w i| + |w j|) ≤ 2 * ε * (∑ k : Fin r, |w k|) := by
      calc
        ε * (|w i| + |w j|) ≤ ε * (2 * ∑ k : Fin r, |w k|) :=
            mul_le_mul_of_nonneg_left (by linarith) hε
        _ = 2 * ε * ∑ k : Fin r, |w k| := by ring
    have htri : |(u i - w i) * (u j - w j) + w i * (u j - w j) + (u i - w i) * w j| ≤
        ε ^ 2 + ε * (|w i| + |w j|) := by
      linarith
    linarith
  have hsum1 :
      |∑ i : Fin r, ∑ j : Fin r, H i j *
          ((u i - w i) * (u j - w j) + w i * (u j - w j) + (u i - w i) * w j)| ≤
        ∑ i : Fin r, ∑ j : Fin r, |H i j *
          ((u i - w i) * (u j - w j) + w i * (u j - w j) + (u i - w i) * w j)| :=
    le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  have hsum2 :
      ∑ i : Fin r, ∑ j : Fin r, |H i j *
          ((u i - w i) * (u j - w j) + w i * (u j - w j) + (u i - w i) * w j)| ≤
        ∑ i : Fin r, ∑ j : Fin r, |H i j| * (ε ^ 2 + 2 * ε * (∑ k : Fin r, |w k|)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have hfac :
      ∑ i : Fin r, ∑ j : Fin r, |H i j| * (ε ^ 2 + 2 * ε * (∑ k : Fin r, |w k|)) =
        (∑ i, ∑ j, |H i j|) * (ε ^ 2 + 2 * ε * (∑ j, |w j|)) := by
    simp only [← Finset.sum_mul]
  exact le_trans hsum1 (le_trans hsum2 hfac.le)

/-- The height matrix is always positive semidefinite over `ℝ`. -/
theorem heightMatrix_posSemidef {n : ℤ} (hn : n ≠ 0) {r : ℕ}
    (Ps : Fin r → (En (n : ℚ)).toAffine.Point) :
    (heightMatrix n Ps).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (heightMatrix_isHermitian n Ps) fun v => ?_
  simp only [star_trivial]
  set H := heightMatrix n Ps
  set A : ℝ := ∑ i, ∑ j, |H i j|
  set W : ℝ := ∑ j, |v j|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have happrox : ∀ k : ℕ, 0 < k →
      -(A * ((1 / (k : ℝ)) ^ 2 + 2 * (1 / (k : ℝ)) * W)) ≤ v ⬝ᵥ (H *ᵥ v) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    let c : Fin r → ℤ := fun i => Int.floor ((k : ℝ) * v i)
    let u : Fin r → ℝ := fun i => (c i : ℝ) / (k : ℝ)
    have hdiff : ∀ i, |u i - v i| ≤ 1 / (k : ℝ) := by
      intro i
      have hf1 : (c i : ℝ) ≤ (k : ℝ) * v i := Int.floor_le _
      have hf2 : (k : ℝ) * v i < (c i : ℝ) + 1 := Int.lt_floor_add_one _
      have hsub : u i - v i = ((c i : ℝ) - (k : ℝ) * v i) / (k : ℝ) := by
        dsimp only [u]
        field_simp [hk_pos.ne']
      rw [hsub, abs_le]
      constructor
      · have h1 : (-1 : ℝ) / (k : ℝ) ≤ ((c i : ℝ) - (k : ℝ) * v i) / (k : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hk_pos.le
        simpa [neg_div] using h1
      · have h2 : ((c i : ℝ) - (k : ℝ) * v i) / (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hk_pos.le
        exact h2
    have hbd := quadForm_diff_bound H u v (by positivity) hdiff
    have hu_nonneg : 0 ≤ u ⬝ᵥ (H *ᵥ u) := by
      have heq : u ⬝ᵥ (H *ᵥ u) = ((fun i => (c i : ℝ)) ⬝ᵥ (H *ᵥ (fun i => (c i : ℝ)))) / (k : ℝ) ^ 2 := by
        simp only [u, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hk_pos.ne']
      rw [heq, quadForm_eq_height_of_int hn Ps c]
      exact div_nonneg (canonicalHeight_nonneg hn _) (sq_nonneg _)
    have h1 := (abs_le.mp hbd).2
    linarith
  by_contra hlt
  have hneg : 0 < -(v ⬝ᵥ (H *ᵥ v)) := neg_pos.mpr (lt_of_not_ge hlt)
  set M_real : ℝ := A * (1 + 2 * W) / (-(v ⬝ᵥ (H *ᵥ v)))
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (max 1 M_real)
  have hk_ge1 : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk_gt
  have hk_pos : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, Nat.cast_zero] at hk_ge1
    linarith
  have hk_gt_M : M_real < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk_gt
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have h1k : (1 / (k : ℝ)) ^ 2 ≤ 1 / (k : ℝ) := by
    rw [sq]
    have hle1 : 1 / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_real_pos]
      linarith
    exact mul_le_of_le_one_right (by positivity) hle1
  have happ := happrox k hk_pos
  have hmul_le : A * ((1 / (k : ℝ)) ^ 2 + 2 * (1 / (k : ℝ)) * W) ≤
      A * (1 + 2 * W) / (k : ℝ) := by
    calc
      A * ((1 / (k : ℝ)) ^ 2 + 2 * (1 / (k : ℝ)) * W)
          ≤ A * (1 / (k : ℝ) + 2 * (1 / (k : ℝ)) * W) := by nlinarith
      _ = A * (1 + 2 * W) / (k : ℝ) := by ring
  have hlt_eps : A * (1 + 2 * W) / (k : ℝ) < -(v ⬝ᵥ (H *ᵥ v)) := by
    rw [div_lt_iff₀ hk_real_pos]
    have hM := (div_lt_iff₀ hneg).mp hk_gt_M
    linarith
  linarith

private lemma dirichlet_simultaneous_approx {r : ℕ} (v : Fin r → ℝ) (M : ℕ) (hM : 0 < M) :
    ∃ (q : ℕ) (c : Fin r → ℤ), 0 < q ∧
      ∀ i : Fin r, |(c i : ℝ) - (q : ℝ) * v i| ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let box : Fin (M ^ r + 1) → (Fin r → Fin M) := fun m i =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((m : ℝ) * v i)), by
      have hfr_nonneg : 0 ≤ Int.fract ((m : ℝ) * v i) := Int.fract_nonneg _
      have hfr_lt : Int.fract ((m : ℝ) * v i) < 1 := Int.fract_lt_one _
      have hmul_lt : (M : ℝ) * Int.fract ((m : ℝ) * v i) < (M : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg hM_pos.le hfr_nonneg)).mpr hmul_lt⟩
  have hcard : Fintype.card (Fin r → Fin M) < Fintype.card (Fin (M ^ r + 1)) := by
    simp [Fintype.card_fin]
  obtain ⟨m₁, m₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  wlog hlt : (m₁ : ℕ) < (m₂ : ℕ) generalizing m₁ m₂
  · have hgt : (m₂ : ℕ) < (m₁ : ℕ) :=
      lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_iff.mpr hne).symm
    exact this m₂ m₁ hne.symm hbox.symm hgt
  refine ⟨(m₂ : ℕ) - (m₁ : ℕ),
    fun i => Int.floor ((m₂ : ℝ) * v i) - Int.floor ((m₁ : ℝ) * v i),
    Nat.sub_pos_of_lt hlt, fun i => ?_⟩
  have hbox_i : (box m₂ i).1 = (box m₁ i).1 := congrArg Fin.val (congrFun hbox i).symm
  dsimp only [box] at hbox_i
  set fl₁ : ℕ := Nat.floor ((M : ℝ) * Int.fract ((m₁ : ℝ) * v i))
  set fl₂ : ℕ := Nat.floor ((M : ℝ) * Int.fract ((m₂ : ℝ) * v i))
  have hfl : fl₂ = fl₁ := hbox_i
  have hf1_le : (fl₁ : ℝ) ≤ (M : ℝ) * Int.fract ((m₁ : ℝ) * v i) :=
    Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _))
  have hf1_lt : (M : ℝ) * Int.fract ((m₁ : ℝ) * v i) < (fl₁ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hf2_le : (fl₁ : ℝ) ≤ (M : ℝ) * Int.fract ((m₂ : ℝ) * v i) := by
    rw [← hfl]
    exact Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _))
  have hf2_lt : (M : ℝ) * Int.fract ((m₂ : ℝ) * v i) < (fl₁ : ℝ) + 1 := by
    rw [← hfl]
    exact Nat.lt_floor_add_one _
  have hM_fract_diff : |(M : ℝ) * Int.fract ((m₁ : ℝ) * v i) -
      (M : ℝ) * Int.fract ((m₂ : ℝ) * v i)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hdiff_eq : ((Int.floor ((m₂ : ℝ) * v i) - Int.floor ((m₁ : ℝ) * v i) : ℤ) : ℝ) -
      (((m₂ : ℕ) - (m₁ : ℕ) : ℕ) : ℝ) * v i =
      Int.fract ((m₁ : ℝ) * v i) - Int.fract ((m₂ : ℝ) * v i) := by
    have hsub : (((m₂ : ℕ) - (m₁ : ℕ) : ℕ) : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) := by
      rw [Nat.cast_sub hlt.le]
    rw [hsub]
    push_cast
    have h1 := Int.floor_add_fract ((m₁ : ℝ) * v i)
    have h2 := Int.floor_add_fract ((m₂ : ℝ) * v i)
    linarith
  rw [hdiff_eq]
  have hM_mul : (M : ℝ) * |Int.fract ((m₁ : ℝ) * v i) - Int.fract ((m₂ : ℝ) * v i)| ≤ 1 := by
    rw [← abs_of_pos hM_pos, ← abs_mul, mul_sub]
    exact hM_fract_diff
  rw [le_div_iff₀ hM_pos, mul_comm]
  exact hM_mul

/-- **Positive-definiteness of the Néron–Tate height matrix** on any `ℤ`-linearly
independent tuple `Ps : Fin r → E_n(ℚ)` (`n ≠ 0`). -/
theorem heightMatrix_posDef {n : ℤ} (hn : n ≠ 0) {r : ℕ}
    (Ps : Fin r → (En (n : ℚ)).toAffine.Point)
    (hli : LinearIndependent ℤ Ps) :
    (heightMatrix n Ps).PosDef := by
  classical
  have hpsd := heightMatrix_posSemidef hn Ps
  refine ⟨hpsd.1, fun x hx => ?_⟩
  let v : Fin r → ℝ := fun i => x i
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hx
    ext i
    exact congrFun h0 i
  have hsum_eq : (x.sum fun i xi => x.sum fun j xj => star xi * heightMatrix n Ps i j * xj) =
      star v ⬝ᵥ (heightMatrix n Ps *ᵥ v) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq]
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg v) (fun heq0 => ?_)
  set H := heightMatrix n Ps
  have hv_dot_v : v ⬝ᵥ (H *ᵥ v) = 0 := by simpa [star_trivial] using heq0.symm
  have hHsymm : Hᵀ = H := heightMatrix_isHermitian n Ps
  have hker_dot : ∀ z : Fin r → ℝ, v ⬝ᵥ (H *ᵥ z) = 0 := by
    intro z
    by_contra ht
    set t : ℝ := v ⬝ᵥ (H *ᵥ z)
    set s : ℝ := -((z ⬝ᵥ (H *ᵥ z)) + 1) / (2 * t)
    have hnn := hpsd.dotProduct_mulVec_nonneg (s • v + z)
    simp only [star_trivial] at hnn
    have hzv : z ⬝ᵥ (H *ᵥ v) = t := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hHsymm, dotProduct_comm]
    have hexp : (s • v + z) ⬝ᵥ (H *ᵥ (s • v + z)) =
        s ^ 2 * (v ⬝ᵥ (H *ᵥ v)) + 2 * s * t + (z ⬝ᵥ (H *ᵥ z)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
          smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hzv]
      dsimp only [t]
      ring
    rw [hexp, hv_dot_v, mul_zero, zero_add] at hnn
    have hmul : 2 * s * t = -((z ⬝ᵥ (H *ᵥ z)) + 1) := by
      dsimp only [s]
      field_simp [ht]
    linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  have hv0_pos : 0 < |v i₀| := abs_pos.mpr hi₀
  set A : ℝ := ∑ i, ∑ j, |H i j|
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set M₀ : ℕ := Nat.ceil (2 / |v i₀|) + 1
  have hM0_pos : 0 < M₀ := by omega
  have hM0_gt : 1 / |v i₀| < (M₀ : ℝ) := by
    have h1 : 1 / |v i₀| < 2 / |v i₀| := by
      exact div_lt_div_of_pos_right (by norm_num) hv0_pos
    have h2 : 2 / |v i₀| ≤ (Nat.ceil (2 / |v i₀|) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (2 / |v i₀|) : ℝ) < (M₀ : ℝ) := by
      dsimp only [M₀]; push_cast; linarith
    linarith
  have approxPoint : ∀ M : ℕ, M₀ ≤ M → ∃ c : Fin r → ℤ,
      c ≠ 0 ∧ canonicalHeight n (∑ i, c i • Ps i) ≤ A / (M : ℝ) ^ 2 := by
    intro M hM_ge
    have hM_pos : 0 < M := lt_of_lt_of_le hM0_pos hM_ge
    have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    obtain ⟨q, c, hq, hc_approx⟩ := dirichlet_simultaneous_approx v M hM_pos
    refine ⟨c, ?_, ?_⟩
    · intro hc0
      have hci0 : c i₀ = 0 := congrFun hc0 i₀
      have hbd := hc_approx i₀
      rw [hci0, Int.cast_zero, zero_sub, abs_neg, abs_mul,
          abs_of_pos (by exact_mod_cast hq : (0 : ℝ) < (q : ℝ))] at hbd
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hvi_le : |v i₀| ≤ 1 / (M : ℝ) := le_trans (le_mul_of_one_le_left hv0_pos.le hq1) hbd
      have hM_gt : 1 / |v i₀| < (M : ℝ) :=
        lt_of_lt_of_le hM0_gt (by exact_mod_cast hM_ge)
      have hinv : 1 / (M : ℝ) < |v i₀| := by
        rw [div_lt_iff₀ hM_real]
        have := (div_lt_iff₀ hv0_pos).mp hM_gt
        linarith
      linarith
    · let u : Fin r → ℝ := fun i => (c i : ℝ)
      let w : Fin r → ℝ := fun i => (q : ℝ) * v i
      let d : Fin r → ℝ := fun i => u i - w i
      have hu_eq : u ⬝ᵥ (H *ᵥ u) = d ⬝ᵥ (H *ᵥ d) := by
        have h_dot_w : ∀ z : Fin r → ℝ, z ⬝ᵥ (H *ᵥ w) = 0 := fun z => by
          have hw_eq : w = (q : ℝ) • v := rfl
          rw [hw_eq, Matrix.mulVec_smul, dotProduct_smul]
          have hzv : z ⬝ᵥ (H *ᵥ v) = 0 := by
            rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hHsymm, dotProduct_comm]
            exact hker_dot z
          rw [hzv, smul_zero]
        have hw_dot : ∀ z : Fin r → ℝ, w ⬝ᵥ (H *ᵥ z) = 0 := fun z => by
          have hw_eq : w = (q : ℝ) • v := rfl
          rw [hw_eq, smul_dotProduct, hker_dot z, smul_zero]
        calc
          u ⬝ᵥ (H *ᵥ u) = u ⬝ᵥ (H *ᵥ u) - u ⬝ᵥ (H *ᵥ w) - w ⬝ᵥ (H *ᵥ u) + w ⬝ᵥ (H *ᵥ w) := by
              rw [h_dot_w u, hw_dot u, h_dot_w w]; ring
          _ = (u - w) ⬝ᵥ (H *ᵥ (u - w)) := by
              simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
              ring
      rw [← quadForm_eq_height_of_int hn Ps c]
      change u ⬝ᵥ (H *ᵥ u) ≤ A / (M : ℝ) ^ 2
      rw [hu_eq]
      refine le_trans (le_abs_self _) ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc
        ∑ i : Fin r, |∑ j : Fin r, d i * (H i j * d j)|
            ≤ ∑ i : Fin r, ∑ j : Fin r, |d i * (H i j * d j)| :=
                Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin r, ∑ j : Fin r, |H i j| * (1 / (M : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have hdi : |d i| ≤ 1 / (M : ℝ) := hc_approx i
              have hdj : |d j| ≤ 1 / (M : ℝ) := hc_approx j
              rw [abs_mul, abs_mul]
              calc
                |d i| * (|H i j| * |d j|)
                    = |H i j| * (|d i| * |d j|) := by ring
                _ ≤ |H i j| * ((1 / (M : ℝ)) * (1 / (M : ℝ))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul hdi hdj (abs_nonneg _) (by positivity)) (abs_nonneg _)
                _ = |H i j| * (1 / (M : ℝ)) ^ 2 := by rw [sq]
        _ = A / (M : ℝ) ^ 2 := by
              simp only [← Finset.sum_mul, A]
              ring
  have hQ_pos_of_ne : ∀ c : Fin r → ℤ, c ≠ 0 →
      0 < canonicalHeight n (∑ i, c i • Ps i) := by
    intro c hc
    refine lt_of_le_of_ne (canonicalHeight_nonneg hn _) (fun hcan0 => ?_)
    obtain ⟨m, hm_pos, hmQ⟩ := (canonicalHeight_eq_zero_iff_torsion hn _).mp hcan0.symm
    have hsum0 : (∑ i, ((m : ℤ) * c i) • Ps i) = 0 := by
      calc
        (∑ i, ((m : ℤ) * c i) • Ps i) = ∑ i, (m : ℤ) • (c i • Ps i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_smul]
        _ = (m : ℤ) • (∑ i, c i • Ps i) := (Finset.smul_sum).symm
        _ = m • (∑ i, c i • Ps i) := natCast_zsmul _ m
        _ = 0 := hmQ
    have hcoeff0 : ∀ i, (m : ℤ) * c i = 0 := (Fintype.linearIndependent_iff.mp hli) _ hsum0
    apply hc
    ext i
    have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm_pos.ne'
    exact (mul_eq_zero.mp (hcoeff0 i)).resolve_left hmZ
  set B₀ : ℕ := Nat.ceil (Real.exp (A + doubleHeightBound n / 3))
  have hbdd_M : ∀ M : ℕ, M₀ ≤ M → ∀ c : Fin r → ℤ,
      canonicalHeight n (∑ i, c i • Ps i) ≤ A / (M : ℝ) ^ 2 →
      pointHeight (∑ i, c i • Ps i) ≤ B₀ := by
    intro M hM_ge c hc_bd
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans hM0_pos hM_ge
    have hM_sq : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM1
    have hcan_le_A : canonicalHeight n (∑ i, c i • Ps i) ≤ A :=
      le_trans hc_bd (div_le_self hA_nonneg hM_sq)
    have hlog_sub := (abs_sub_le_iff.mp (abs_canonicalHeight_sub_logHeight hn (∑ i, c i • Ps i))).2
    have hlog_le : logHeight n (∑ i, c i • Ps i) ≤ A + doubleHeightBound n / 3 := by linarith
    rw [logHeight_eq] at hlog_le
    have hexp : (pointHeight (∑ i, c i • Ps i) : ℝ) ≤
        Real.exp (A + doubleHeightBound n / 3) := by
      calc
        (pointHeight (∑ i, c i • Ps i) : ℝ)
            = Real.exp (Real.log (pointHeight (∑ i, c i • Ps i) : ℝ)) :=
                (Real.exp_log (by exact_mod_cast pointHeight_pos _)).symm
        _ ≤ Real.exp (A + doubleHeightBound n / 3) := Real.exp_le_exp.mpr hlog_le
    exact_mod_cast le_trans hexp (Nat.le_ceil _)
  have hfin : Set.Finite { Q : (En (n : ℚ)).toAffine.Point | pointHeight Q ≤ B₀ } :=
    northcott_en (n : ℚ) B₀
  let S_pos : Finset (En (n : ℚ)).toAffine.Point :=
    hfin.toFinset.filter (fun Q => 0 < canonicalHeight n Q)
  obtain ⟨c₀, hc₀_ne, hc₀_bd⟩ := approxPoint M₀ le_rfl
  set Q₀ := ∑ i, c₀ i • Ps i
  have hQ₀_mem : Q₀ ∈ S_pos := by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hbdd_M M₀ le_rfl c₀ hc₀_bd, hQ_pos_of_ne c₀ hc₀_ne⟩
  have hS_ne : S_pos.Nonempty := ⟨Q₀, hQ₀_mem⟩
  set δ : ℝ := S_pos.inf' hS_ne (canonicalHeight n)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun Q hQ => (Finset.mem_filter.mp hQ).2
  set M₁ : ℕ := max M₀ (Nat.ceil (A / δ) + 1)
  have hM1_ge : M₀ ≤ M₁ := le_max_left _ _
  have hM1_gt : A / δ < (M₁ : ℝ) := by
    have h1 : A / δ ≤ (Nat.ceil (A / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (A / δ) : ℝ) < (Nat.ceil (A / δ) + 1 : ℕ) := by push_cast; linarith
    have h3 : ((Nat.ceil (A / δ) + 1 : ℕ) : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_right M₀ _
    linarith
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast lt_of_lt_of_le hM0_pos hM1_ge
  obtain ⟨c₁, hc₁_ne, hc₁_bd⟩ := approxPoint M₁ hM1_ge
  set Q₁ := ∑ i, c₁ i • Ps i
  have hQ₁_mem : Q₁ ∈ S_pos := by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hbdd_M M₁ hM1_ge c₁ hc₁_bd, hQ_pos_of_ne c₁ hc₁_ne⟩
  have hδ_le : δ ≤ canonicalHeight n Q₁ := Finset.inf'_le (canonicalHeight n) hQ₁_mem
  have hlt_δ : A / (M₁ : ℝ) ^ 2 < δ := by
    have hM1_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_trans hM0_pos hM1_ge
    have hM_le_sq : (M₁ : ℝ) ≤ (M₁ : ℝ) ^ 2 := by nlinarith
    have h1 : A / (M₁ : ℝ) ^ 2 ≤ A / (M₁ : ℝ) := by
      rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
      · simp [← hA0]
      · exact div_le_div_of_nonneg_left hA_nonneg hM1_pos hM_le_sq
    have h2 : A / (M₁ : ℝ) < δ := by
      rw [div_lt_iff₀ hM1_pos]
      have := (div_lt_iff₀ hδ_pos).mp hM1_gt
      linarith
    exact lt_of_le_of_lt h1 h2
  linarith

/-- **Strict positivity of the BSD Regulator**:
for every nonzero integer `n` and every `ℤ`-linearly independent tuple
`Ps : Fin r → E_n(ℚ)`, `0 < bsdRegulator n Ps`. -/
theorem bsdRegulator_pos {n : ℤ} (hn : n ≠ 0) {r : ℕ}
    (Ps : Fin r → (En (n : ℚ)).toAffine.Point)
    (hli : LinearIndependent ℤ Ps) :
    0 < bsdRegulator n Ps :=
  (heightMatrix_posDef hn Ps hli).det_pos

end RegulatorPositivity

end Bsd389a1
