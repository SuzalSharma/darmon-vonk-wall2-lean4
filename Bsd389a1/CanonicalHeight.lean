import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic
import Bsd389a1.MordellWeil

/-!
# Néron–Tate Canonical Height on Congruent-Number Curves `E_n`

Building on `Bsd389a1.MordellWeil` (`pointHeight`, `northcott_en`, `doubling_height_lower_bound_nat`),
we construct the logarithmic height `logHeight` and the Néron–Tate canonical height
`canonicalHeight` via Tate's telescoping limit on `E_n : y^2 = x^3 - n^2 x` (`n ≠ 0`):

1. `logHeight_nonneg`, `logHeight_zero`, `logHeight_neg`.
2. `abs_logHeight_double_sub_four_mul`: `|h(2P) - 4 h(P)| ≤ C`.
3. `hSeq_cauchy`, `canonicalHeight`, `canonicalHeight_nonneg`, `canonicalHeight_zero`,
   `canonicalHeight_double`, `abs_canonicalHeight_sub_logHeight`.
4. `canonicalHeight_eq_zero_iff_torsion`: `ĥ(P) = 0 ↔ ∃ m > 0, m • P = 0`.
-/

namespace Bsd389a1

open WeierstrassCurve Filter Topology

section LogarithmicHeight

/-- Logarithmic naive height `h(P) = log (max 1 (H(P)))` on `E_n(ℚ)`. -/
noncomputable def logHeight (n : ℤ) (P : (En (n : ℚ)).toAffine.Point) : ℝ :=
  Real.log (max 1 (pointHeight P : ℝ))

lemma logHeight_eq (n : ℤ) (P : (En (n : ℚ)).toAffine.Point) :
    logHeight n P = Real.log (pointHeight P : ℝ) := by
  have h1 : (1 : ℝ) ≤ (pointHeight P : ℝ) := by exact_mod_cast pointHeight_pos P
  simp [logHeight, max_eq_right h1]

theorem logHeight_nonneg (n : ℤ) (P : (En (n : ℚ)).toAffine.Point) :
    0 ≤ logHeight n P := by
  rw [logHeight_eq]
  exact Real.log_nonneg (by exact_mod_cast pointHeight_pos P)

@[simp]
theorem logHeight_zero (n : ℤ) : logHeight n 0 = 0 := by
  simp [logHeight_eq]

@[simp]
theorem logHeight_neg (n : ℤ) (P : (En (n : ℚ)).toAffine.Point) :
    logHeight n (-P) = logHeight n P := by
  simp [logHeight_eq, pointHeight_neg]

end LogarithmicHeight

section DoublingHeightDifference

/-- Explicit doubling constant for `|h(2P) - 4 h(P)|` on `E_n`. -/
noncomputable def doubleHeightBound (n : ℤ) : ℝ :=
  Real.log (max (16 * n.natAbs ^ 6) ((1 + n.natAbs ^ 2) ^ 2 + 4 * (1 + n.natAbs ^ 2) + 1) : ℝ)

lemma doubleHeightBound_nonneg (n : ℤ) : 0 ≤ doubleHeightBound n := by
  have h1 : (1 : ℕ) ≤ (1 + n.natAbs ^ 2) ^ 2 + 4 * (1 + n.natAbs ^ 2) + 1 := by omega
  have hle : (1 : ℕ) ≤ max (16 * n.natAbs ^ 6) ((1 + n.natAbs ^ 2) ^ 2 + 4 * (1 + n.natAbs ^ 2) + 1) :=
    le_trans h1 (le_max_right _ _)
  exact Real.log_nonneg (by exact_mod_cast hle)

/-- **Doubling height upper bound (in `ℕ`)**:
`H(2P) ≤ C_up(n) * H(P)^4` for every `P : E_n(ℚ)`. -/
theorem doubling_height_upper_bound_nat {n : ℤ} (_hn : n ≠ 0)
    (P : (En (n : ℚ)).toAffine.Point) :
    pointHeight (P + P) ≤ ((1 + n.natAbs ^ 2) ^ 2 + 4 * (1 + n.natAbs ^ 2) + 1) * pointHeight P ^ 4 := by
  set C_up : ℕ := (1 + n.natAbs ^ 2) ^ 2 + 4 * (1 + n.natAbs ^ 2) + 1
  have hCup_ge : 1 ≤ C_up := by omega
  rcases P with _ | ⟨x, y, h⟩
  · change pointHeight (0 + 0 : (En (n : ℚ)).toAffine.Point) ≤
      C_up * pointHeight (0 : (En (n : ℚ)).toAffine.Point) ^ 4
    rw [add_zero, pointHeight_zero, one_pow, mul_one]
    exact hCup_ge
  · have hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := (En_equation_iff (n : ℚ) x y).mp h.1
    by_cases hy0 : y = 0
    · have hy_neg : y = (En (n : ℚ)).toAffine.negY x y := by
        simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, hy0]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy_neg, pointHeight_zero]
      have hP4 : 1 ≤ pointHeight (.some x y h : (En (n : ℚ)).toAffine.Point) ^ 4 :=
        Nat.one_le_pow 4 _ (pointHeight_pos _)
      exact le_trans hCup_ge (Nat.le_mul_of_pos_right _ hP4)
    · have hy_ne : y ≠ (En (n : ℚ)).toAffine.negY x y := by
        intro hy_eq
        apply hy0
        have : y = -y := by
          simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hy_eq
        linarith
      have hx0 : x ≠ 0 := by
        intro hx0
        rw [hx0, zero_pow three_ne_zero, mul_zero, sub_zero] at hcurve
        exact hy0 (sq_eq_zero_iff.mp hcurve)
      have haddX : (En (n : ℚ)).toAffine.addX x x ((En (n : ℚ)).toAffine.slope x x y y) =
          ((x ^ 2 + (n : ℚ) ^ 2) / (2 * y)) ^ 2 := by
        have hy' : y ≠ -y := fun hneg => hy0 (by linarith)
        have hadd1 : (En (n : ℚ)).toAffine.addX x x ((En (n : ℚ)).toAffine.slope x x y y) =
            ((3 * x ^ 2 - (n : ℚ) ^ 2) / (2 * y)) ^ 2 - 2 * x := by
          simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
                WeierstrassCurve.Affine.slope, hy']
          field_simp [hy0]; ring
        rw [hadd1]
        field_simp [hy0]
        rw [hcurve]
        ring
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne]
      change ratHeight ((En (n : ℚ)).toAffine.addX x x ((En (n : ℚ)).toAffine.slope x x y y)) ≤
        C_up * ratHeight x ^ 4
      rw [haddX]
      set r : ℤ := x.num
      set s : ℤ := (x.den : ℤ)
      have hs0 : s ≠ 0 := Int.natCast_ne_zero.mpr x.den_nz
      have hr0 : r ≠ 0 := Rat.num_ne_zero.mpr hx0
      set A : ℤ := (r ^ 2 + n ^ 2 * s ^ 2) ^ 2
      set B : ℤ := 4 * r * s * (r ^ 2 - n ^ 2 * s ^ 2)
      have hsub_ne : r ^ 2 - n ^ 2 * s ^ 2 ≠ 0 := by
        intro h0
        have hxsq : x ^ 2 = (n : ℚ) ^ 2 := by
          rw [← Rat.num_div_den x]
          have h0Q : (r : ℚ) ^ 2 - (n : ℚ) ^ 2 * (s : ℚ) ^ 2 = 0 := by exact_mod_cast h0
          have hsQ : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs0
          field_simp [hsQ]
          linear_combination h0Q
        apply hy0
        have hy2 : y ^ 2 = 0 := by
          rw [hcurve, show x ^ 3 - (n : ℚ) ^ 2 * x = x * (x ^ 2 - (n : ℚ) ^ 2) by ring, hxsq]
          ring
        exact sq_eq_zero_iff.mp hy2
      have hB0 : B ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr0) hs0) hsub_ne
      have hdiv_eq : ((x ^ 2 + (n : ℚ) ^ 2) / (2 * y)) ^ 2 = (A : ℚ) / (B : ℚ) := by
        have hsQ : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs0
        have hx_eq : x = (r : ℚ) / (s : ℚ) := (Rat.num_div_den x).symm
        calc
          ((x ^ 2 + (n : ℚ) ^ 2) / (2 * y)) ^ 2
              = (x ^ 2 + (n : ℚ) ^ 2) ^ 2 / (4 * y ^ 2) := by ring
          _ = (x ^ 2 + (n : ℚ) ^ 2) ^ 2 / (4 * x * (x ^ 2 - (n : ℚ) ^ 2)) := by
              rw [hcurve]; ring
          _ = (A : ℚ) / (B : ℚ) := by
              rw [hx_eq]
              dsimp only [A, B]
              push_cast
              field_simp [hsQ, hr0, hsub_ne]
      rw [hdiv_eq]
      set M : ℕ := ratHeight x
      have hr_le : r.natAbs ≤ M := natAbs_num_le_ratHeight x
      have hs_le : x.den ≤ M := den_le_ratHeight x
      have hsum_le : r.natAbs ^ 2 + n.natAbs ^ 2 * x.den ^ 2 ≤ (1 + n.natAbs ^ 2) * M ^ 2 := by
        have h1 : r.natAbs ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hr_le 2
        have h2 : n.natAbs ^ 2 * x.den ^ 2 ≤ n.natAbs ^ 2 * M ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs_le 2)
        nlinarith
      have hA_le : A.natAbs ≤ C_up * M ^ 4 := by
        have hA_nat : A.natAbs = (r.natAbs ^ 2 + n.natAbs ^ 2 * x.den ^ 2) ^ 2 := by
          dsimp only [A, s]
          rw [Int.natAbs_pow, Int.natAbs_add_of_nonneg (sq_nonneg r) (by positivity)]
          simp [Int.natAbs_mul, Int.natAbs_pow]
        have hA_sq : A.natAbs ≤ (1 + n.natAbs ^ 2) ^ 2 * M ^ 4 := by
          rw [hA_nat]
          calc
            (r.natAbs ^ 2 + n.natAbs ^ 2 * x.den ^ 2) ^ 2
                ≤ ((1 + n.natAbs ^ 2) * M ^ 2) ^ 2 := Nat.pow_le_pow_left hsum_le 2
            _ = (1 + n.natAbs ^ 2) ^ 2 * M ^ 4 := by ring
        exact le_trans hA_sq (Nat.mul_le_mul_right _ (by omega))
      have hB_le : B.natAbs ≤ C_up * M ^ 4 := by
        have hB_nat : B.natAbs = 4 * r.natAbs * x.den * (r ^ 2 - n ^ 2 * s ^ 2).natAbs := by
          dsimp only [B, s]
          simp only [Int.natAbs_mul, Int.natAbs_natCast]
          rfl
        have hdiff_le : (r ^ 2 - n ^ 2 * s ^ 2).natAbs ≤ (1 + n.natAbs ^ 2) * M ^ 2 := by
          have htri := Int.natAbs_sub_le (r ^ 2) (n ^ 2 * s ^ 2)
          simp only [Int.natAbs_mul, Int.natAbs_pow, s, Int.natAbs_natCast] at htri
          exact le_trans htri hsum_le
        have h1 : 4 * r.natAbs * x.den ≤ 4 * M * M := by nlinarith
        have hB_bound : B.natAbs ≤ 4 * (1 + n.natAbs ^ 2) * M ^ 4 := by
          rw [hB_nat]
          calc
            4 * r.natAbs * x.den * (r ^ 2 - n ^ 2 * s ^ 2).natAbs
                ≤ (4 * M * M) * ((1 + n.natAbs ^ 2) * M ^ 2) := Nat.mul_le_mul h1 hdiff_le
            _ = 4 * (1 + n.natAbs ^ 2) * M ^ 4 := by ring
        exact le_trans hB_bound (Nat.mul_le_mul_right _ (by omega))
      exact le_trans (ratHeight_div_le hB0) (max_le hA_le hB_le)

lemma abs_logHeight_double_sub_four_mul_bound {n : ℤ} (hn : n ≠ 0)
    (P : (En (n : ℚ)).toAffine.Point) :
    |logHeight n (P + P) - 4 * logHeight n P| ≤ doubleHeightBound n := by
  set M : ℕ := max (16 * n.natAbs ^ 6) ((1 + n.natAbs ^ 2) ^ 2 + 4 * (1 + n.natAbs ^ 2) + 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have h1 : 1 ≤ M := le_trans (by omega) (le_max_right _ _)
    exact_mod_cast h1
  have hP_pos : (0 : ℝ) < (pointHeight P : ℝ) := by exact_mod_cast pointHeight_pos P
  have h2P_pos : (0 : ℝ) < (pointHeight (P + P) : ℝ) := by exact_mod_cast pointHeight_pos (P + P)
  have hlowN : pointHeight P ^ 4 ≤ M * pointHeight (P + P) :=
    le_trans (doubling_height_lower_bound_nat hn P) (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hupN : pointHeight (P + P) ≤ M * pointHeight P ^ 4 :=
    le_trans (doubling_height_upper_bound_nat hn P) (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hlowR : (pointHeight P : ℝ) ^ 4 ≤ (M : ℝ) * (pointHeight (P + P) : ℝ) := by
    exact_mod_cast hlowN
  have hupR : (pointHeight (P + P) : ℝ) ≤ (M : ℝ) * (pointHeight P : ℝ) ^ 4 := by
    exact_mod_cast hupN
  have hM_eq : Real.log (M : ℝ) = doubleHeightBound n := by
    dsimp only [M, doubleHeightBound]
    push_cast
    rfl
  have hlog_low : 4 * logHeight n P ≤ doubleHeightBound n + logHeight n (P + P) := by
    have hlog := Real.log_le_log (pow_pos hP_pos 4) hlowR
    rw [Real.log_pow, Real.log_mul hM_pos.ne' h2P_pos.ne', hM_eq] at hlog
    simp only [logHeight_eq]
    norm_num at hlog
    linarith
  have hlog_up : logHeight n (P + P) ≤ doubleHeightBound n + 4 * logHeight n P := by
    have hlog := Real.log_le_log h2P_pos hupR
    rw [Real.log_mul hM_pos.ne' (pow_pos hP_pos 4).ne', Real.log_pow, hM_eq] at hlog
    simp only [logHeight_eq]
    norm_num at hlog
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Two-sided doubling height inequality**:
`|h(2P) - 4 h(P)| ≤ C` uniformly for all `P : E_n(ℚ)`. -/
theorem abs_logHeight_double_sub_four_mul {n : ℤ} (hn : n ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : (En (n : ℚ)).toAffine.Point,
      |logHeight n (P + P) - 4 * logHeight n P| ≤ C :=
  ⟨doubleHeightBound n, doubleHeightBound_nonneg n, abs_logHeight_double_sub_four_mul_bound hn⟩

end DoublingHeightDifference

section CanonicalHeight

/-- Tate's dyadic height sequence `h(2^k • P) / 4^k`. -/
noncomputable def hSeq (n : ℤ) (P : (En (n : ℚ)).toAffine.Point) (k : ℕ) : ℝ :=
  logHeight n ((2 ^ k) • P) / (4 : ℝ) ^ k

lemma hSeq_step_dist {n : ℤ} (hn : n ≠ 0) (P : (En (n : ℚ)).toAffine.Point) (k : ℕ) :
    dist (hSeq n P k) (hSeq n P (k + 1)) ≤ (doubleHeightBound n / 4) * (1 / 4 : ℝ) ^ k := by
  have hmul : (2 ^ (k + 1) : ℕ) • P = (2 ^ k) • P + (2 ^ k) • P := by
    rw [show (2 ^ (k + 1) : ℕ) = 2 ^ k + 2 ^ k by ring, add_nsmul]
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ (k + 1) := by positivity
  have hdiff : hSeq n P (k + 1) - hSeq n P k =
      (logHeight n ((2 ^ k) • P + (2 ^ k) • P) - 4 * logHeight n ((2 ^ k) • P)) / (4 : ℝ) ^ (k + 1) := by
    simp only [hSeq, hmul]
    have h4k0 : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [h4k0]
    ring
  rw [dist_comm, Real.dist_eq, hdiff, abs_div, abs_of_pos h4k_pos]
  have hbd := abs_logHeight_double_sub_four_mul_bound hn ((2 ^ k) • P)
  calc
    |logHeight n ((2 ^ k) • P + (2 ^ k) • P) - 4 * logHeight n ((2 ^ k) • P)| / (4 : ℝ) ^ (k + 1)
        ≤ doubleHeightBound n / (4 : ℝ) ^ (k + 1) := div_le_div_of_nonneg_right hbd h4k_pos.le
    _ = (doubleHeightBound n / 4) * (1 / 4 : ℝ) ^ k := by
        rw [pow_succ', one_div, inv_pow]; ring

/-- Cauchyness of `hSeq n P` by geometric telescoping. -/
theorem hSeq_cauchy {n : ℤ} (hn : n ≠ 0) (P : (En (n : ℚ)).toAffine.Point) :
    CauchySeq (hSeq n P) :=
  cauchySeq_of_le_geometric (1 / 4 : ℝ) (doubleHeightBound n / 4) (by norm_num)
    (hSeq_step_dist hn P)

/-- **Néron–Tate canonical height** `ĥ(P) = lim_{k → ∞} h(2^k • P) / 4^k` on `E_n(ℚ)`. -/
noncomputable def canonicalHeight (n : ℤ) (P : (En (n : ℚ)).toAffine.Point) : ℝ :=
  Filter.limUnder Filter.atTop (hSeq n P)

theorem tendsto_hSeq {n : ℤ} (hn : n ≠ 0) (P : (En (n : ℚ)).toAffine.Point) :
    Filter.Tendsto (hSeq n P) Filter.atTop (𝓝 (canonicalHeight n P)) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hSeq_cauchy hn P)
  have hlim : canonicalHeight n P = l := hl.limUnder_eq
  rwa [hlim]

theorem canonicalHeight_nonneg {n : ℤ} (hn : n ≠ 0) (P : (En (n : ℚ)).toAffine.Point) :
    0 ≤ canonicalHeight n P := by
  refine ge_of_tendsto (tendsto_hSeq hn P) (Filter.Eventually.of_forall fun k => ?_)
  exact div_nonneg (logHeight_nonneg n _) (by positivity)

@[simp]
theorem canonicalHeight_zero (n : ℤ) : canonicalHeight n 0 = 0 := by
  have h0 : hSeq n 0 = fun _ => (0 : ℝ) := by
    ext k
    simp [hSeq]
  rw [canonicalHeight, h0]
  exact tendsto_const_nhds.limUnder_eq

theorem canonicalHeight_double {n : ℤ} (hn : n ≠ 0) (P : (En (n : ℚ)).toAffine.Point) :
    canonicalHeight n (P + P) = 4 * canonicalHeight n P := by
  have hshift : ∀ k : ℕ, hSeq n (P + P) k = 4 * hSeq n P (k + 1) := by
    intro k
    have hsm : (2 ^ k) • (P + P) = (2 ^ (k + 1)) • P := by
      rw [← two_nsmul P, ← mul_nsmul, show 2 * 2 ^ k = 2 ^ (k + 1) by ring]
    simp only [hSeq, hsm]
    have h4k0 : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [h4k0]
    ring
  have h_eq_fn : hSeq n (P + P) = fun k => 4 * hSeq n P (k + 1) := funext hshift
  have ht1 : Filter.Tendsto (hSeq n (P + P)) Filter.atTop (𝓝 (canonicalHeight n (P + P))) :=
    tendsto_hSeq hn (P + P)
  have ht2 : Filter.Tendsto (fun k => 4 * hSeq n P (k + 1)) Filter.atTop
      (𝓝 (4 * canonicalHeight n P)) :=
    ((tendsto_hSeq hn P).comp (Filter.tendsto_add_atTop_nat 1)).const_mul 4
  rw [h_eq_fn] at ht1
  exact tendsto_nhds_unique ht1 ht2

@[simp]
theorem canonicalHeight_neg {n : ℤ} (hn : n ≠ 0) (P : (En (n : ℚ)).toAffine.Point) :
    canonicalHeight n (-P) = canonicalHeight n P := by
  have h_eq : hSeq n (-P) = hSeq n P := by
    ext k
    simp [hSeq, logHeight_neg]
  have ht1 : Filter.Tendsto (hSeq n (-P)) Filter.atTop (𝓝 (canonicalHeight n (-P))) :=
    tendsto_hSeq hn (-P)
  rw [h_eq] at ht1
  exact tendsto_nhds_unique ht1 (tendsto_hSeq hn P)

theorem canonicalHeight_pow_two_smul {n : ℤ} (hn : n ≠ 0)
    (P : (En (n : ℚ)).toAffine.Point) (k : ℕ) :
    canonicalHeight n ((2 ^ k) • P) = (4 : ℝ) ^ k * canonicalHeight n P := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsm : (2 ^ (k + 1)) • P = (2 ^ k) • P + (2 ^ k) • P := by
        rw [show (2 ^ (k + 1) : ℕ) = 2 ^ k + 2 ^ k by ring, add_nsmul]
      rw [hsm, canonicalHeight_double hn, ih, pow_succ']
      ring

theorem abs_canonicalHeight_sub_logHeight {n : ℤ} (hn : n ≠ 0)
    (P : (En (n : ℚ)).toAffine.Point) :
    |canonicalHeight n P - logHeight n P| ≤ doubleHeightBound n / 3 := by
  have hdist := dist_le_of_le_geometric_of_tendsto₀ (1 / 4 : ℝ) (doubleHeightBound n / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) (hSeq_step_dist hn P) (tendsto_hSeq hn P)
  have h0 : hSeq n P 0 = logHeight n P := by simp [hSeq]
  rw [h0, dist_comm, Real.dist_eq] at hdist
  have hconst : (doubleHeightBound n / 4) / (1 - (1 / 4 : ℝ)) = doubleHeightBound n / 3 := by ring
  linarith

/-- **Torsion characterization of `canonicalHeight n P = 0`**:
`ĥ(P) = 0` if and only if `P` is a torsion point (`∃ m > 0, m • P = 0`). -/
theorem canonicalHeight_eq_zero_iff_torsion {n : ℤ} (hn : n ≠ 0)
    (P : (En (n : ℚ)).toAffine.Point) :
    canonicalHeight n P = 0 ↔ ∃ m : ℕ, 0 < m ∧ m • P = 0 := by
  constructor
  · intro h0
    set B : ℕ := Nat.ceil (Real.exp (doubleHeightBound n / 3))
    have h_bdd : ∀ k : ℕ, pointHeight ((2 ^ k) • P) ≤ B := by
      intro k
      have hcan : canonicalHeight n ((2 ^ k) • P) = 0 := by
        rw [canonicalHeight_pow_two_smul hn P k, h0, mul_zero]
      have hdiff := abs_canonicalHeight_sub_logHeight hn ((2 ^ k) • P)
      rw [hcan, zero_sub, abs_neg, abs_of_nonneg (logHeight_nonneg n _), logHeight_eq] at hdiff
      have hexp : (pointHeight ((2 ^ k) • P) : ℝ) ≤ Real.exp (doubleHeightBound n / 3) := by
        calc
          (pointHeight ((2 ^ k) • P) : ℝ)
              = Real.exp (Real.log (pointHeight ((2 ^ k) • P) : ℝ)) :=
                  (Real.exp_log (by exact_mod_cast pointHeight_pos _)).symm
          _ ≤ Real.exp (doubleHeightBound n / 3) := Real.exp_le_exp.mpr hdiff
      exact Nat.le_ceil _ |>.trans' (by exact_mod_cast Nat.ceil_mono (by exact hexp)) |> fun _ => by
        exact_mod_cast le_trans hexp (Nat.le_ceil _)
    have hfin : Set.Finite { Q : (En (n : ℚ)).toAffine.Point | pointHeight Q ≤ B } :=
      northcott_en (n : ℚ) B
    have : Finite { Q : (En (n : ℚ)).toAffine.Point // pointHeight Q ≤ B } := hfin.to_subtype
    let g : ℕ → { Q : (En (n : ℚ)).toAffine.Point // pointHeight Q ≤ B } :=
      fun k => ⟨(2 ^ k) • P, h_bdd k⟩
    obtain ⟨a, b, hab, hgab⟩ := Finite.exists_ne_map_eq_of_infinite g
    have h_eq : (2 ^ a) • P = (2 ^ b) • P := congrArg Subtype.val hgab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hpow_lt : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hlt
      refine ⟨2 ^ b - 2 ^ a, Nat.sub_pos_of_lt hpow_lt, ?_⟩
      have hsum : (2 ^ b - 2 ^ a) + 2 ^ a = 2 ^ b := Nat.sub_add_cancel hpow_lt.le
      apply add_right_cancel (b := (2 ^ a) • P)
      rw [← add_nsmul, hsum, zero_add, h_eq]
    · have hpow_lt : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) hgt
      refine ⟨2 ^ a - 2 ^ b, Nat.sub_pos_of_lt hpow_lt, ?_⟩
      have hsum : (2 ^ a - 2 ^ b) + 2 ^ b = 2 ^ a := Nat.sub_add_cancel hpow_lt.le
      apply add_right_cancel (b := (2 ^ b) • P)
      rw [← add_nsmul, hsum, zero_add, h_eq]
  · rintro ⟨m, hm_pos, hmP⟩
    let S : Finset (En (n : ℚ)).toAffine.Point :=
      (Finset.range m).image (fun j => j • P)
    let M : ℝ := S.sup' (by
      refine ⟨0 • P, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_pos, rfl⟩⟩) (logHeight n)
    have hbdd : ∀ k : ℕ, logHeight n ((2 ^ k) • P) ≤ M := by
      intro k
      have hmod : (2 ^ k) • P = (2 ^ k % m) • P := by
        have hdiv := Nat.div_add_mod (2 ^ k) m
        calc
          (2 ^ k) • P = (m * (2 ^ k / m) + 2 ^ k % m) • P := by rw [hdiv]
          _ = (m * (2 ^ k / m)) • P + (2 ^ k % m) • P := by rw [add_nsmul]
          _ = (2 ^ k / m) • (m • P) + (2 ^ k % m) • P := by rw [mul_nsmul]
          _ = (2 ^ k % m) • P := by rw [hmP, nsmul_zero, zero_add]
      rw [hmod]
      refine Finset.le_sup' (logHeight n) ?_
      exact Finset.mem_image.mpr ⟨2 ^ k % m, Finset.mem_range.mpr (Nat.mod_lt _ hm_pos), rfl⟩
    have ht_zero : Filter.Tendsto (fun k : ℕ => M * (4 : ℝ)⁻¹ ^ k) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
        (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul M
    have ht_sq : Filter.Tendsto (hSeq n P) Filter.atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_zero ?_ ?_
      · intro k
        exact div_nonneg (logHeight_nonneg n _) (by positivity)
      · intro k
        simp only [hSeq, inv_pow, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hbdd k) (by positivity)
    exact tendsto_nhds_unique (tendsto_hSeq hn P) ht_sq

end CanonicalHeight

end Bsd389a1
