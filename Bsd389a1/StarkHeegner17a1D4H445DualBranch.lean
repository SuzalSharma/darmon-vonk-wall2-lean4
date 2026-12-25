import Bsd389a1.StarkHeegner19a1D4H445Point
import Bsd389a1.StarkHeegner17a1ThreeCurveMilestone

/-!
# Dual-Branch $D_4$ Hilbert Class Field $H_{445}$ and $E_{17a1}$ Points

Formalizes the dual-branch structure of $H_{445} = \mathbb{Q}(\sqrt{5}, \sqrt{(19+\sqrt{5})/2})
= \mathbb{Q}(\sqrt{89}, \sqrt{19 + 2\sqrt{89}})$ and its Stark–Heegner point on Cremona `17a1`:
1. Dual-branch quartic `g445_89(X) := X^4 - 38*X^2 + 5`, irreducibility mod 3 / over `ℤ` / over `ℚ`,
   total reality on `[-7, -6]`, `[-1, 0]`, `[0, 1]`, `[6, 7]`, discriminant `2^12 * 5 * 89^2`,
   and $p = 17$ splitting/inertness witnesses.
2. Exact dihedral bridge `H445_dihedral_dual_branch_bridge` between `f445` and `g445_89`.
3. Non-abelian $D_4$ point `P_D4_17a1_H445_on_E17a1`, conjugate `P_D4_17a1_H445_tau_on_E17a1`,
   and `P_D4_17a1_H445_galois_negation`.
4. Exact trace point `P_445_trace_on_E17a1` on $E_{17a1}^{(445)}(\mathbb{Q})$.
-/

namespace Bsd389a1

open Polynomial

section StarkHeegner17a1D4H445DualBranch

/-! ### 1. Dual-Branch Quartic `g445_89` -/

noncomputable def g445_89 : Polynomial ℤ :=
  X ^ 4 - 38 * X ^ 2 + 5

def g445_89_eval {K : Type*} [Ring K] (x : K) : K :=
  x ^ 4 - 38 * x ^ 2 + 5

lemma g445_89_monic : g445_89.Monic := by
  unfold g445_89
  monicity!

lemma g445_89_natDegree : g445_89.natDegree = 4 := by
  unfold g445_89
  compute_degree!

private lemma monic_irreducible_of_irreducible_map_zmod445_89 {p : ℕ} [Fact p.Prime]
    {f : Polynomial ℤ} (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) : Irreducible f := by
  set φ := Int.castRingHom (ZMod p)
  have ha_unit_aux : ∀ a b : Polynomial ℤ, f = a * b →
      IsUnit a.leadingCoeff ∧ IsUnit b.leadingCoeff := by
    intro a b hab
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hab, hf.leadingCoeff]
    exact ⟨IsUnit.of_mul_eq_one b.leadingCoeff hlc,
      IsUnit.of_mul_eq_one a.leadingCoeff (by rw [mul_comm]; exact hlc)⟩
  refine ⟨fun hu => hirr.not_isUnit (hu.map (mapRingHom φ)), ?_⟩
  intro a b hab
  obtain ⟨ha_unit, hb_unit⟩ := ha_unit_aux a b hab
  have ha_deg : (a.map φ).natDegree = a.natDegree :=
    le_antisymm natDegree_map_le (le_natDegree_of_ne_zero (by
      rw [coeff_map]; exact IsUnit.ne_zero (ha_unit.map φ)))
  have hb_deg : (b.map φ).natDegree = b.natDegree :=
    le_antisymm natDegree_map_le (le_natDegree_of_ne_zero (by
      rw [coeff_map]; exact IsUnit.ne_zero (hb_unit.map φ)))
  have hmap_mul : f.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  rcases hirr.isUnit_or_isUnit hmap_mul with hau | hbu
  · left
    have h0 : a.natDegree = 0 := by rw [← ha_deg, Polynomial.natDegree_eq_zero_of_isUnit hau]
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    have hlc_eq : a.coeff 0 = a.leadingCoeff := by rw [leadingCoeff, h0]
    rw [hlc_eq]
    exact ha_unit.map C
  · right
    have h0 : b.natDegree = 0 := by rw [← hb_deg, Polynomial.natDegree_eq_zero_of_isUnit hbu]
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    have hlc_eq : b.coeff 0 = b.leadingCoeff := by rw [leadingCoeff, h0]
    rw [hlc_eq]
    exact hb_unit.map C

private lemma g445_89_mod3_eq :
    g445_89.map (Int.castRingHom (ZMod 3)) = X ^ 4 + X ^ 2 + 2 := by
  simp only [g445_89, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have hm38 : (-38 : Polynomial (ZMod 3)) = 1 := by
    rw [neg_eq_iff_add_eq_zero, ← map_ofNat C 38, ← map_one C, ← map_add,
      show (38 + 1 : ZMod 3) = 0 from rfl, map_zero]
  have h5 : (5 : Polynomial (ZMod 3)) = 2 := by
    rw [← map_ofNat C 5, ← map_ofNat C 2, show (5 : ZMod 3) = 2 from rfl]
  rw [sub_eq_add_neg, ← neg_mul, hm38, one_mul, h5]

theorem g445_89_irreducible_mod_3 :
    Irreducible (g445_89.map (Int.castRingHom (ZMod 3))) := by
  rw [g445_89_mod3_eq]
  have hf145 : (f145.map (Int.castRingHom (ZMod 3))) = X ^ 4 + X ^ 2 + 2 := by
    simp only [f145, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
    have hm11 : (-11 : Polynomial (ZMod 3)) = 1 := by
      rw [neg_eq_iff_add_eq_zero, ← map_ofNat C 11, ← map_one C, ← map_add,
        show (11 + 1 : ZMod 3) = 0 from rfl, map_zero]
    have h29 : (29 : Polynomial (ZMod 3)) = 2 := by
      rw [← map_ofNat C 29, ← map_ofNat C 2, show (29 : ZMod 3) = 2 from rfl]
    rw [sub_eq_add_neg, ← neg_mul, hm11, one_mul, h29]
  rw [← hf145]
  exact f145_irreducible_mod_3

theorem g445_89_irreducible_int : Irreducible g445_89 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact monic_irreducible_of_irreducible_map_zmod445_89 g445_89_monic g445_89_irreducible_mod_3

theorem g445_89_irreducible_rat : Irreducible (g445_89.map (Int.castRingHom ℚ)) :=
  g445_89_monic.irreducible_iff_irreducible_map_fraction_map.mp g445_89_irreducible_int

private lemma g445_89_eval_real_points :
    g445_89_eval (-7 : ℝ) = 544 ∧
    g445_89_eval (-6 : ℝ) = -67 ∧
    g445_89_eval (-1 : ℝ) = -32 ∧
    g445_89_eval (0 : ℝ) = 5 ∧
    g445_89_eval (1 : ℝ) = -32 ∧
    g445_89_eval (6 : ℝ) = -67 ∧
    g445_89_eval (7 : ℝ) = 544 := by
  unfold g445_89_eval
  norm_num

private lemma g445_89_eval_continuous : Continuous (g445_89_eval : ℝ → ℝ) := by
  unfold g445_89_eval
  continuity

theorem g445_89_totally_real :
    ∃ r₁ r₂ r₃ r₄ : ℝ,
      r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧
      g445_89_eval r₁ = 0 ∧ g445_89_eval r₂ = 0 ∧
      g445_89_eval r₃ = 0 ∧ g445_89_eval r₄ = 0 := by
  obtain ⟨hm7, hm6, hm1, h0, h1, h6, h7⟩ := g445_89_eval_real_points
  have hcont := g445_89_eval_continuous
  have hI1 : (0 : ℝ) ∈ Set.Icc (g445_89_eval (-6)) (g445_89_eval (-7)) := by
    rw [hm6, hm7]; norm_num
  obtain ⟨r₁, ⟨_, hr1_hi⟩, hr1⟩ :=
    intermediate_value_Icc' (by norm_num : (-7 : ℝ) ≤ -6) hcont.continuousOn hI1
  have hI2 : (0 : ℝ) ∈ Set.Icc (g445_89_eval (-1)) (g445_89_eval 0) := by
    rw [hm1, h0]; norm_num
  obtain ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hr2⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hcont.continuousOn hI2
  have hI3 : (0 : ℝ) ∈ Set.Icc (g445_89_eval 1) (g445_89_eval 0) := by
    rw [h1, h0]; norm_num
  obtain ⟨r₃, ⟨hr3_lo, hr3_hi⟩, hr3⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hI3
  have hI4 : (0 : ℝ) ∈ Set.Icc (g445_89_eval 6) (g445_89_eval 7) := by
    rw [h6, h7]; norm_num
  obtain ⟨r₄, ⟨hr4_lo, _⟩, hr4⟩ :=
    intermediate_value_Icc (by norm_num : (6 : ℝ) ≤ 7) hcont.continuousOn hI4
  have hr1_lt_r2 : r₁ < r₂ :=
    lt_of_le_of_lt hr1_hi (lt_of_lt_of_le (by norm_num : (-6 : ℝ) < -1) hr2_lo)
  have hr2_lt : r₂ < 0 :=
    lt_of_le_of_ne hr2_hi (fun h => by rw [h, h0] at hr2; norm_num at hr2)
  have hr3_gt : 0 < r₃ :=
    lt_of_le_of_ne hr3_lo (fun h => by rw [← h, h0] at hr3; norm_num at hr3)
  have hr3_lt_r4 : r₃ < r₄ :=
    lt_of_le_of_lt hr3_hi (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 6) hr4_lo)
  exact ⟨r₁, r₂, r₃, r₄, hr1_lt_r2, hr2_lt.trans hr3_gt, hr3_lt_r4,
    hr1, hr2, hr3, hr4⟩

theorem g445_89_discriminant_and_p17_split :
    16 * 5 * (38 ^ 2 - 4 * 5) ^ 2 = (162222080 : ℤ) ∧
    (162222080 : ℤ) = 2 ^ 12 * 5 * 89 ^ 2 ∧
    (89 : ZMod 17) = 2 ^ 2 ∧
    (∀ a : ZMod 17, a ^ 2 ≠ 5) ∧
    (∀ a : ZMod 17, a ^ 2 ≠ (19 + 2 * 2 : ZMod 17)) := by
  refine ⟨by norm_num, by norm_num, by decide, ?_, ?_⟩
  · intro a; fin_cases a <;> decide
  · intro a; fin_cases a <;> decide

/-! ### 2. Exact Dihedral Bridge between `f445` and `g445_89` -/

theorem H445_dihedral_dual_branch_bridge {K : Type*} [Field K] [CharZero K]
    (s5 s89 r_p r_m : K)
    (hs5 : s5 ^ 2 = 5) (hs89 : s89 ^ 2 = 89)
    (hrp : 2 * r_p ^ 2 = 19 + s5) (hrm : 2 * r_m ^ 2 = 19 - s5)
    (hrpm : r_p * r_m = s89) :
    let u_p : K := r_p + r_m
    let u_m : K := r_p - r_m
    u_p ^ 2 = 19 + 2 * s89 ∧
    u_m ^ 2 = 19 - 2 * s89 ∧
    u_p * u_m = s5 ∧
    (u_p ^ 4 - 38 * u_p ^ 2 + 5 = 0 ∧ u_m ^ 4 - 38 * u_m ^ 2 + 5 = 0) ∧
    (r_p ^ 4 - 19 * r_p ^ 2 + 89 = 0 ∧ r_m ^ 4 - 19 * r_m ^ 2 + 89 = 0) := by
  intro u_p u_m
  have hu_p2 : u_p ^ 2 = 19 + 2 * s89 := by
    dsimp only [u_p]
    linear_combination (1 / 2 : K) * hrp + (1 / 2 : K) * hrm + 2 * hrpm
  have hu_m2 : u_m ^ 2 = 19 - 2 * s89 := by
    dsimp only [u_m]
    linear_combination (1 / 2 : K) * hrp + (1 / 2 : K) * hrm - 2 * hrpm
  refine ⟨hu_p2, hu_m2, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only [u_p, u_m]
    linear_combination (1 / 2 : K) * hrp - (1 / 2 : K) * hrm
  · linear_combination (u_p ^ 2 - (19 - 2 * s89)) * hu_p2 + 4 * hs89
  · linear_combination (u_m ^ 2 - (19 + 2 * s89)) * hu_m2 + 4 * hs89
  · linear_combination (1 / 2 * r_p ^ 2 - (19 - s5) / 4) * hrp + (1 / 4 : K) * hs5
  · linear_combination (1 / 2 * r_m ^ 2 - (19 + s5) / 4) * hrm + (1 / 4 : K) * hs5

/-! ### 3. Non-Abelian $D_4$ Point $P_{D_4}^{(17a1)}$ and Conjugate $P_{D_4}^\tau$ on $E_{17a1}$ -/

theorem P_D4_17a1_H445_on_E17a1 {K : Type*} [Field K] [CharZero K]
    (s89 u_p : K) (hs89 : s89 ^ 2 = 89) (hu : u_p ^ 2 = 19 + 2 * s89) :
    let x : K := (487 + 29 * s89) / 8
    let y : K := (-x - 1 + ((447 - 111 * s89) / 2) * u_p) / 2
    y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - x - 14 ∧
      u_p ^ 4 - 38 * u_p ^ 2 + 5 = 0 := by
  intro x y
  constructor
  · dsimp only [x, y]
    have h1 : ((-((487 + 29 * s89) / 8) - 1 + (447 - 111 * s89) / 2 * u_p) / 2) ^ 2 +
        (487 + 29 * s89) / 8 *
          ((-((487 + 29 * s89) / 8) - 1 + (447 - 111 * s89) / 2 * u_p) / 2) +
        (-((487 + 29 * s89) / 8) - 1 + (447 - 111 * s89) / 2 * u_p) / 2 =
        (((447 - 111 * s89) / 2) ^ 2 * u_p ^ 2 - ((487 + 29 * s89) / 8 + 1) ^ 2) / 4 := by
      ring
    rw [h1, hu]
    have hs89_3 : s89 ^ 3 = 89 * s89 := by linear_combination s89 * hs89
    ring_nf
    rw [hs89_3, hs89]
    ring
  · linear_combination (u_p ^ 2 - (19 - 2 * s89)) * hu + 4 * hs89

theorem P_D4_17a1_H445_tau_on_E17a1 {K : Type*} [Field K] [CharZero K]
    (s89 u_m : K) (hs89 : s89 ^ 2 = 89) (hu : u_m ^ 2 = 19 - 2 * s89) :
    let x : K := (487 - 29 * s89) / 8
    let y : K := (-x - 1 + ((447 + 111 * s89) / 2) * u_m) / 2
    y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - x - 14 ∧
      u_m ^ 4 - 38 * u_m ^ 2 + 5 = 0 := by
  intro x y
  constructor
  · dsimp only [x, y]
    have h1 : ((-((487 - 29 * s89) / 8) - 1 + (447 + 111 * s89) / 2 * u_m) / 2) ^ 2 +
        (487 - 29 * s89) / 8 *
          ((-((487 - 29 * s89) / 8) - 1 + (447 + 111 * s89) / 2 * u_m) / 2) +
        (-((487 - 29 * s89) / 8) - 1 + (447 + 111 * s89) / 2 * u_m) / 2 =
        (((447 + 111 * s89) / 2) ^ 2 * u_m ^ 2 - ((487 - 29 * s89) / 8 + 1) ^ 2) / 4 := by
      ring
    rw [h1, hu]
    have hs89_3 : s89 ^ 3 = 89 * s89 := by linear_combination s89 * hs89
    ring_nf
    rw [hs89_3, hs89]
    ring
  · linear_combination (u_m ^ 2 - (19 + 2 * s89)) * hu + 4 * hs89

theorem P_D4_17a1_H445_galois_negation {K : Type*} [Field K] [CharZero K]
    (s89 u_p : K) :
    let x : K := (487 + 29 * s89) / 8
    let y : K := (-x - 1 + ((447 - 111 * s89) / 2) * u_p) / 2
    let y' : K := (-x - 1 + ((447 - 111 * s89) / 2) * (-u_p)) / 2
    y + y' + x + 1 = 0 := by
  intro x y y'
  dsimp only [x, y, y']
  ring

/-! ### 4. Exact Trace Point `P_445` on $E_{17a1}^{(445)}(\mathbb{Q})$ -/

theorem P_445_trace_on_E17a1 {K : Type*} [Field K] [CharZero K]
    (s445 : K) (hs445 : s445 ^ 2 = 445) :
    let x : K := 301 / 64
    let y : K := (-1460 + 205 * s445) / 512
    y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - x - 14 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((205 / 512) ^ 2 : K) * hs445

end StarkHeegner17a1D4H445DualBranch

end Bsd389a1
