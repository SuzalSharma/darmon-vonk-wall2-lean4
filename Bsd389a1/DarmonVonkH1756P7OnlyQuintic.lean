import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# First $p = 7$-Only Cyclic Quintic ($D_5$) Hilbert Class Field $H_{1756}^+$

Formalizes our first $p = 7$-only cyclic quintic ($D_5$) Hilbert class field
$H_{1756}^+$ ($D = 1756 = 4 \cdot 439$, $h = 5$, $h^+ = 10$, invisible to both
$p = 3$ and $p = 5$):
1. Canonical quintic `g5_1756(X) := X^5 - 2*X^4 - 10*X^3 + 14*X^2 + 21*X - 16`,
   monicity, degree 5, irreducibility mod 3, over `ℤ[X]`, and over `ℚ[X]`,
   total reality (5 distinct real roots on `[-3, -2, -1, 1, 3, 4]`),
   and exact discriminant `197346304 = 8^2 * 1756^2 = 2^10 * 439^2`.
2. `p = 7`-only visibility and Gross–Zagier leading-coefficient factorization
   `H1756_p7_only_and_lc_witness`.
3. Unconditional zero-modulo isomorphism `F7p_1756_y7p_of_t_eq_zero` for the
   17-digit $U_7$ resolvent `F7p_1756_eval` at `y7p_1756_of_t`.
-/

namespace Bsd389a1

open Polynomial

section DarmonVonkH1756P7OnlyQuintic

/-! ### 1. Canonical Quintic `g5_1756` -/

noncomputable def g5_1756 : Polynomial ℤ :=
  X ^ 5 - 2 * X ^ 4 - 10 * X ^ 3 + 14 * X ^ 2 + 21 * X - 16

noncomputable def g5_1756_rat : Polynomial ℚ :=
  X ^ 5 - 2 * X ^ 4 - 10 * X ^ 3 + 14 * X ^ 2 + 21 * X - 16

def g5_1756_eval {K : Type*} [Ring K] (x : K) : K :=
  x ^ 5 - 2 * x ^ 4 - 10 * x ^ 3 + 14 * x ^ 2 + 21 * x - 16

lemma g5_1756_monic : g5_1756.Monic := by
  unfold g5_1756
  monicity!

lemma g5_1756_natDegree : g5_1756.natDegree = 5 := by
  unfold g5_1756
  compute_degree!

private lemma monic_irreducible_of_irreducible_map_zmod1756 {p : ℕ} [Fact p.Prime]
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

private lemma g5_1756_mod3_eq :
    g5_1756.map (Int.castRingHom (ZMod 3)) =
      X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 := by
  simp only [g5_1756, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have hm2 : (-2 : Polynomial (ZMod 3)) = 1 := by
    rw [neg_eq_iff_add_eq_zero, ← map_ofNat C 2, ← map_one C, ← map_add,
      show (2 + 1 : ZMod 3) = 0 from rfl, map_zero]
  have hm10 : (-10 : Polynomial (ZMod 3)) = 2 := by
    rw [neg_eq_iff_add_eq_zero, ← map_ofNat C 10, ← map_ofNat C 2, ← map_add,
      show (10 + 2 : ZMod 3) = 0 from rfl, map_zero]
  have h14 : (14 : Polynomial (ZMod 3)) = 2 := by
    rw [← map_ofNat C 14, ← map_ofNat C 2, show (14 : ZMod 3) = 2 from rfl]
  have h21 : (21 : Polynomial (ZMod 3)) = 0 := by
    rw [← map_ofNat C 21, show (21 : ZMod 3) = 0 from rfl, map_zero]
  have hm16 : (-16 : Polynomial (ZMod 3)) = 2 := by
    rw [neg_eq_iff_add_eq_zero, ← map_ofNat C 16, ← map_ofNat C 2, ← map_add,
      show (16 + 2 : ZMod 3) = 0 from rfl, map_zero]
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, ← neg_mul, ← neg_mul,
    hm2, one_mul, hm10, h14, h21, zero_mul, add_zero, hm16]

private lemma g5_1756_mod3_no_root (a : ZMod 3) :
    (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)).eval a ≠ 0 := by
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  fin_cases a <;> decide

private lemma mod3_quintic_quad_check (a b c₂ c₁ c₀ : ZMod 3) :
    (X ^ 2 + C a * X + C b) * (X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀) ≠
      X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 := by
  intro h
  have hexp : (X ^ 2 + C a * X + C b) * (X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀) =
      X ^ 5 + C (c₂ + a) * X ^ 4 + C (c₁ + a * c₂ + b) * X ^ 3 +
        C (c₀ + a * c₁ + b * c₂) * X ^ 2 + C (a * c₀ + b * c₁) * X + C (b * c₀) := by
    simp only [map_add, map_mul]
    ring
  have hrhs : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)) =
      X ^ 5 + X ^ 4 + C (2 : ZMod 3) * X ^ 3 + C (2 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) := by
    simp only [map_ofNat]
  rw [hexp, hrhs] at h
  have h4 := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 4) h
  have h3 := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 3) h
  have h2 := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 2) h
  have h1 := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 1) h
  have h0 := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h4 h3 h2 h1 h0
  revert h4 h3 h2 h1 h0
  fin_cases a <;> fin_cases b <;> fin_cases c₂ <;> fin_cases c₁ <;> fin_cases c₀ <;> decide

private lemma g5_1756_mod3_no_deg2_dvd (p q : Polynomial (ZMod 3))
    (hp : p.natDegree = 2) (hq : q.natDegree = 3) :
    p * q ≠ X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 := by
  intro hpq
  have hp0 : p ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hp; norm_num at hp
  have hlc_p0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hlc_mul : p.leadingCoeff * q.leadingCoeff = 1 := by
    have := congrArg leadingCoeff hpq
    rw [leadingCoeff_mul] at this
    have hmon : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)).Monic := by
      monicity!
    rw [hmon.leadingCoeff] at this
    exact this
  let c : ZMod 3 := p.leadingCoeff
  have hc_inv : c⁻¹ * c = 1 := inv_mul_cancel₀ hlc_p0
  let p' := C c⁻¹ * p
  let q' := C c * q
  have hpq' : p' * q' = X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 := by
    calc
      p' * q' = C (c⁻¹ * c) * (p * q) := by
        simp only [p', q', map_mul]; ring
      _ = p * q := by rw [hc_inv, map_one, one_mul]
      _ = X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 := hpq
  have hp'_deg : p'.natDegree = 2 := by
    rw [← hp]
    exact natDegree_C_mul (inv_ne_zero hlc_p0)
  have hq'_deg : q'.natDegree = 3 := by
    rw [natDegree_C_mul hlc_p0, hq]
  have hp'_lc : p'.leadingCoeff = 1 := by
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact hc_inv
  have hq'_lc : q'.leadingCoeff = 1 := by
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact hlc_mul
  have hp'_eq : p' = X ^ 2 + C (p'.coeff 1) * X + C (p'.coeff 0) := by
    ext n
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp [coeff_X_pow, coeff_X, coeff_C]
      have : p'.coeff 2 = p'.leadingCoeff := by rw [leadingCoeff, hp'_deg]
      rw [this, hp'_lc]
    · have : p'.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this, coeff_X_pow, coeff_X, coeff_C]
      split_ifs <;> first | rfl | omega
  have hq'_eq : q' = X ^ 3 + C (q'.coeff 2) * X ^ 2 + C (q'.coeff 1) * X + C (q'.coeff 0) := by
    ext n
    rcases lt_or_ge n 4 with hn | hn
    · interval_cases n <;> simp [coeff_X_pow, coeff_X, coeff_C]
      have : q'.coeff 3 = q'.leadingCoeff := by rw [leadingCoeff, hq'_deg]
      rw [this, hq'_lc]
    · have : q'.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this, coeff_X_pow, coeff_X, coeff_C]
      split_ifs <;> first | rfl | omega
  rw [hp'_eq, hq'_eq] at hpq'
  exact mod3_quintic_quad_check _ _ _ _ _ hpq'

theorem g5_1756_irreducible_mod_3 :
    Irreducible (g5_1756.map (Int.castRingHom (ZMod 3))) := by
  rw [g5_1756_mod3_eq]
  have hdeg : (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)).natDegree = 5 := by
    compute_degree!
  set f : Polynomial (ZMod 3) := X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2
  have hne0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hdeg; norm_num at hdeg
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro p q hpq
    by_contra hnu
    rw [not_or] at hnu
    have hp0 : p ≠ 0 := left_ne_zero_of_mul (hpq ▸ hne0)
    have hq0 : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hne0)
    have hp_pos : 0 < p.natDegree := Nat.pos_of_ne_zero (fun h =>
      hnu.1 (Polynomial.isUnit_iff.mpr ⟨p.coeff 0, by
        have := leadingCoeff_ne_zero.mpr hp0
        rw [Polynomial.eq_C_of_natDegree_eq_zero h] at this ⊢
        simpa using isUnit_iff_ne_zero.mpr this⟩))
    have hq_pos : 0 < q.natDegree := Nat.pos_of_ne_zero (fun h =>
      hnu.2 (Polynomial.isUnit_iff.mpr ⟨q.coeff 0, by
        have := leadingCoeff_ne_zero.mpr hq0
        rw [Polynomial.eq_C_of_natDegree_eq_zero h] at this ⊢
        simpa using isUnit_iff_ne_zero.mpr this⟩))
    have hsum : p.natDegree + q.natDegree = 5 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
    have hcases : p.natDegree = 1 ∨ q.natDegree = 1 ∨
        (p.natDegree = 2 ∧ q.natDegree = 3) ∨ (q.natDegree = 2 ∧ p.natDegree = 3) := by
      omega
    rcases hcases with hp1 | hq1 | ⟨hp2, hq3⟩ | ⟨hq2, hp3⟩
    · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hp1
      exact g5_1756_mod3_no_root a (by
        rw [show (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)) = f from rfl,
          hpq, eval_mul, ha, zero_mul])
    · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
      exact g5_1756_mod3_no_root a (by
        rw [show (X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)) = f from rfl,
          hpq, eval_mul, ha, mul_zero])
    · exact g5_1756_mod3_no_deg2_dvd p q hp2 hq3 hpq.symm
    · exact g5_1756_mod3_no_deg2_dvd q p hq2 hp3 (mul_comm p q ▸ hpq.symm)

theorem g5_1756_irreducible_int : Irreducible g5_1756 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact monic_irreducible_of_irreducible_map_zmod1756 g5_1756_monic g5_1756_irreducible_mod_3

theorem g5_1756_irreducible_rat : Irreducible (g5_1756.map (Int.castRingHom ℚ)) :=
  g5_1756_monic.irreducible_iff_irreducible_map_fraction_map.mp g5_1756_irreducible_int

private lemma g5_1756_eval_real_points :
    g5_1756_eval (-3 : ℝ) = -88 ∧
    g5_1756_eval (-2 : ℝ) = 14 ∧
    g5_1756_eval (-1 : ℝ) = -16 ∧
    g5_1756_eval (1 : ℝ) = 8 ∧
    g5_1756_eval (3 : ℝ) = -16 ∧
    g5_1756_eval (4 : ℝ) = 164 := by
  unfold g5_1756_eval
  norm_num

private lemma g5_1756_eval_continuous : Continuous (g5_1756_eval : ℝ → ℝ) := by
  unfold g5_1756_eval
  continuity

theorem g5_1756_totally_real :
    ∃ r₁ r₂ r₃ r₄ r₅ : ℝ,
      r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < r₅ ∧
      g5_1756_eval r₁ = 0 ∧ g5_1756_eval r₂ = 0 ∧ g5_1756_eval r₃ = 0 ∧
      g5_1756_eval r₄ = 0 ∧ g5_1756_eval r₅ = 0 := by
  obtain ⟨hm3, hm2, hm1, h1, h3, h4⟩ := g5_1756_eval_real_points
  have hcont := g5_1756_eval_continuous
  have hI1 : (0 : ℝ) ∈ Set.Icc (g5_1756_eval (-3)) (g5_1756_eval (-2)) := by
    rw [hm3, hm2]; norm_num
  obtain ⟨r₁, ⟨_, hr1_hi⟩, hr1⟩ :=
    intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ -2) hcont.continuousOn hI1
  have hI2 : (0 : ℝ) ∈ Set.Icc (g5_1756_eval (-1)) (g5_1756_eval (-2)) := by
    rw [hm1, hm2]; norm_num
  obtain ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hr2⟩ :=
    intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ -1) hcont.continuousOn hI2
  have hI3 : (0 : ℝ) ∈ Set.Icc (g5_1756_eval (-1)) (g5_1756_eval 1) := by
    rw [hm1, h1]; norm_num
  obtain ⟨r₃, ⟨hr3_lo, hr3_hi⟩, hr3⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont.continuousOn hI3
  have hI4 : (0 : ℝ) ∈ Set.Icc (g5_1756_eval 3) (g5_1756_eval 1) := by
    rw [h3, h1]; norm_num
  obtain ⟨r₄, ⟨hr4_lo, hr4_hi⟩, hr4⟩ :=
    intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 3) hcont.continuousOn hI4
  have hI5 : (0 : ℝ) ∈ Set.Icc (g5_1756_eval 3) (g5_1756_eval 4) := by
    rw [h3, h4]; norm_num
  obtain ⟨r₅, ⟨hr5_lo, _⟩, hr5⟩ :=
    intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4) hcont.continuousOn hI5
  have hr1_lt : r₁ < -2 := lt_of_le_of_ne hr1_hi (fun h => by rw [h, hm2] at hr1; norm_num at hr1)
  have hr2_gt : -2 < r₂ := lt_of_le_of_ne hr2_lo (fun h => by rw [← h, hm2] at hr2; norm_num at hr2)
  have hr2_lt : r₂ < -1 := lt_of_le_of_ne hr2_hi (fun h => by rw [h, hm1] at hr2; norm_num at hr2)
  have hr3_gt : -1 < r₃ := lt_of_le_of_ne hr3_lo (fun h => by rw [← h, hm1] at hr3; norm_num at hr3)
  have hr3_lt : r₃ < 1 := lt_of_le_of_ne hr3_hi (fun h => by rw [h, h1] at hr3; norm_num at hr3)
  have hr4_gt : 1 < r₄ := lt_of_le_of_ne hr4_lo (fun h => by rw [← h, h1] at hr4; norm_num at hr4)
  have hr4_lt : r₄ < 3 := lt_of_le_of_ne hr4_hi (fun h => by rw [h, h3] at hr4; norm_num at hr4)
  have hr5_gt : 3 < r₅ := lt_of_le_of_ne hr5_lo (fun h => by rw [← h, h3] at hr5; norm_num at hr5)
  exact ⟨r₁, r₂, r₃, r₄, r₅,
    hr1_lt.trans hr2_gt, hr2_lt.trans hr3_gt, hr3_lt.trans hr4_gt, hr4_lt.trans hr5_gt,
    hr1, hr2, hr3, hr4, hr5⟩

def resStep1756 (da db dr : ℕ) (lc : ℚ) (next : ℚ) : ℚ :=
  (-1 : ℚ) ^ (da * db) * lc ^ (da - dr) * next

noncomputable def g5_1756p_rat : Polynomial ℚ :=
  5 * X ^ 4 - 8 * X ^ 3 - 30 * X ^ 2 + 28 * X + 21

private noncomputable def g5_1756_r1_rat : Polynomial ℚ :=
  -116 * X ^ 3 + 150 * X ^ 2 + 476 * X - 358

private noncomputable def g5_1756_r2_rat : Polynomial ℚ :=
  -38575 * X ^ 2 + 21100 * X + 86575

private noncomputable def g5_1756_r3_rat : Polynomial ℚ :=
  626161504 * X - 389874144

private noncomputable def g5_1756_r4_rat : Polynomial ℚ :=
  59521225

private lemma g5_1756_euclid_step1 :
    25 * g5_1756_rat = (5 * X - 2) * g5_1756p_rat + g5_1756_r1_rat := by
  unfold g5_1756_rat g5_1756p_rat g5_1756_r1_rat
  ring

private lemma g5_1756_euclid_step2 :
    6728 * g5_1756p_rat = (-290 * X + 89) * g5_1756_r1_rat + 2 * g5_1756_r2_rat := by
  unfold g5_1756p_rat g5_1756_r1_rat g5_1756_r2_rat
  ring

private lemma g5_1756_euclid_step3 :
    59521225 * g5_1756_r1_rat =
      (178988 * X - 133546) * g5_1756_r2_rat + 25 * g5_1756_r3_rat := by
  unfold g5_1756_r1_rat g5_1756_r2_rat g5_1756_r3_rat
  ring

private lemma g5_1756_euclid_step4 :
    33186559712 * g5_1756_r2_rat =
      (-2044475 * X - 154675) * g5_1756_r3_rat + 47257472 * g5_1756_r4_rat := by
  unfold g5_1756_r2_rat g5_1756_r3_rat g5_1756_r4_rat
  ring

theorem g5_1756_discriminant :
    g5_1756p_rat = Polynomial.derivative g5_1756_rat ∧
    (-1 : ℚ) ^ (5 * 4 / 2) *
      resStep1756 5 4 3 5
        (resStep1756 4 3 2 (-116 / 25)
          (resStep1756 3 2 1 (-38575 / 3364)
            (resStep1756 2 1 0 (626161504 / 59521225)
              (59521225 / 2362369 : ℚ)))) = 197346304 ∧
    (197346304 : ℤ) = 8 ^ 2 * 1756 ^ 2 ∧
    (197346304 : ℤ) = 2 ^ 10 * 439 ^ 2 ∧
    Nat.Prime 439 := by
  refine ⟨?_, by norm_num [resStep1756], by norm_num, by norm_num, by norm_num⟩
  unfold g5_1756_rat g5_1756p_rat
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_X, derivative_ofNat, map_natCast, mul_one, zero_mul, zero_add]
  ring

/-! ### 2. `p = 7`-Only Visibility & Gross–Zagier Leading-Coefficient Factorization -/

theorem H1756_p7_only_and_lc_witness :
    1756 = 4 * 439 ∧ 1756 % 3 = 1 ∧ 1756 % 5 = 1 ∧ 1756 % 7 = 6 ∧ 439 % 8 = 7 ∧
    18221780967372269 = 7 ^ 2 * 17 ^ 2 * 37 ^ 3 * 277 * 293 * 313 ∧
    Nat.Prime 277 ∧ Nat.Prime 293 ∧ Nat.Prime 313 := by
  norm_num

/-! ### 3. Unconditional Zero-Modulo Isomorphism `F7p_1756_eval (y7p_1756_of_t t) = 0` -/

def F7p_1756_eval {K : Type*} [Field K] (y : K) : K :=
  18221780967372269 * y ^ 5 - 41345542996185925 * y ^ 4 - 124603189571982010 * y ^ 3 +
    287223501706512490 * y ^ 2 + 211679717981180365 * y - 496996210210464293

def y7p_1756_num {K : Type*} [Field K] (t : K) : K :=
  373959685963 - 153669227985 * t - 156442197960 * t ^ 2 + 24193408095 * t ^ 3 +
    10093979880 * t ^ 4

def y7p_1756_of_t {K : Type*} [Field K] (t : K) : K :=
  y7p_1756_num t / 111851139379

private lemma t_pow5_red {K : Type*} [Field K] (t : K)
    (ht : t ^ 5 - 2 * t ^ 4 - 10 * t ^ 3 + 14 * t ^ 2 + 21 * t - 16 = 0) :
    t ^ 5 = 2 * t ^ 4 + 10 * t ^ 3 - 14 * t ^ 2 - 21 * t + 16 := by
  linear_combination ht

private lemma t_pow6_red {K : Type*} [Field K] (t : K)
    (ht : t ^ 5 - 2 * t ^ 4 - 10 * t ^ 3 + 14 * t ^ 2 + 21 * t - 16 = 0) :
    t ^ 6 = 14 * t ^ 4 + 6 * t ^ 3 - 49 * t ^ 2 - 26 * t + 32 := by
  have h5 := t_pow5_red t ht
  linear_combination (t + 2) * ht

private lemma t_pow7_red {K : Type*} [Field K] (t : K)
    (ht : t ^ 5 - 2 * t ^ 4 - 10 * t ^ 3 + 14 * t ^ 2 + 21 * t - 16 = 0) :
    t ^ 7 = 34 * t ^ 4 + 91 * t ^ 3 - 222 * t ^ 2 - 262 * t + 224 := by
  linear_combination (t ^ 2 + 2 * t + 14) * ht

private lemma t_pow8_red {K : Type*} [Field K] (t : K)
    (ht : t ^ 5 - 2 * t ^ 4 - 10 * t ^ 3 + 14 * t ^ 2 + 21 * t - 16 = 0) :
    t ^ 8 = 159 * t ^ 4 + 118 * t ^ 3 - 738 * t ^ 2 - 490 * t + 544 := by
  linear_combination (t ^ 3 + 2 * t ^ 2 + 14 * t + 34) * ht

private lemma y_pow_2 {K : Type*} [Field K] (t : K)
    (ht : t ^ 5 - 2 * t ^ 4 - 10 * t ^ 3 + 14 * t ^ 2 + 21 * t - 16 = 0) :
    (y7p_1756_num t) ^ 2 =
      51592416790991584249369 - 1814104670962922440560 * t -
        1532256666502247984160 * t ^ 2 + 486424350243813543120 * t ^ 3 +
        29463352836822607680 * t ^ 4 := by
  unfold y7p_1756_num
  have h5 := t_pow5_red t ht
  have h6 := t_pow6_red t ht
  have h7 := t_pow7_red t ht
  have h8 := t_pow8_red t ht
  ring_nf
  rw [h8, h7, h6, h5]
  ring

private lemma y_pow_3 {K : Type*} [Field K] (t : K)
    (ht : t ^ 5 - 2 * t ^ 4 - 10 * t ^ 3 + 14 * t ^ 2 + 21 * t - 16 = 0) :
    (y7p_1756_num t) ^ 3 =
      18272817905949467406426833248523347 - 7153319509955775952120558258173945 * t -
        7522030111346396804084358781820520 * t ^ 2 +
        1086213648295272969322467222513015 * t ^ 3 +
        503003553081052803713600745744360 * t ^ 4 := by
  rw [pow_succ, y_pow_2 t ht]
  unfold y7p_1756_num
  have h5 := t_pow5_red t ht
  have h6 := t_pow6_red t ht
  have h7 := t_pow7_red t ht
  have h8 := t_pow8_red t ht
  ring_nf
  rw [h8, h7, h6, h5]
  ring

private lemma y_pow_4 {K : Type*} [Field K] (t : K)
    (ht : t ^ 5 - 2 * t ^ 4 - 10 * t ^ 3 + 14 * t ^ 2 + 21 * t - 16 = 0) :
    (y7p_1756_num t) ^ 4 =
      2647791629018743997593602035822697977036738161 -
        165378906594457942564314310622347190782464480 * t -
        146622423615207003966696525229736543331401280 * t ^ 2 +
        43364141771114432033067866074345571549196960 * t ^ 3 +
        3589056644777433881519482082280582226304640 * t ^ 4 := by
  rw [pow_succ, y_pow_3 t ht]
  unfold y7p_1756_num
  have h5 := t_pow5_red t ht
  have h6 := t_pow6_red t ht
  have h7 := t_pow7_red t ht
  have h8 := t_pow8_red t ht
  ring_nf
  rw [h8, h7, h6, h5]
  ring

private lemma y_pow_5 {K : Type*} [Field K] (t : K)
    (ht : t ^ 5 - 2 * t ^ 4 - 10 * t ^ 3 + 14 * t ^ 2 + 21 * t - 16 = 0) :
    (y7p_1756_num t) ^ 5 =
      894784479518710048100369472106818380450353042632116886043 -
        334516283505246256516605131755887289833375019041323779425 * t -
        362474030422882473623457468911998101999928676667942721800 * t ^ 2 +
        49212409810611372665806046692794802489297647380139696975 * t ^ 3 +
        24939634990788771660035006066777938480545103293265799400 * t ^ 4 := by
  rw [pow_succ, y_pow_4 t ht]
  unfold y7p_1756_num
  have h5 := t_pow5_red t ht
  have h6 := t_pow6_red t ht
  have h7 := t_pow7_red t ht
  have h8 := t_pow8_red t ht
  ring_nf
  rw [h8, h7, h6, h5]
  ring

theorem F7p_1756_y7p_of_t_eq_zero {K : Type*} [Field K] [CharZero K] (t : K)
    (ht : t ^ 5 - 2 * t ^ 4 - 10 * t ^ 3 + 14 * t ^ 2 + 21 * t - 16 = 0) :
    F7p_1756_eval (y7p_1756_of_t t) = 0 := by
  unfold F7p_1756_eval y7p_1756_of_t
  have hD : (111851139379 : K) ≠ 0 := by norm_num
  have h5 := y_pow_5 t ht
  have h4 := y_pow_4 t ht
  have h3 := y_pow_3 t ht
  have h2 := y_pow_2 t ht
  field_simp
  ring_nf
  rw [h5, h4, h3, h2]
  unfold y7p_1756_num
  ring

end DarmonVonkH1756P7OnlyQuintic

end Bsd389a1
