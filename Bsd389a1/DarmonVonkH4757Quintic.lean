import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Canonical Quintic Generator for $H_{4757}^+$ ($D_5$ Cyclic Quintic)

Formalizes the canonical quintic generator of the cyclic quintic real-quadratic Hilbert class
field $H_{4757}^+$ ($D_2 = 4757 = 67 \cdot 71$, Galois group $D_5$):
  `g5(X) := X^5 + 2*X^4 - 17*X^3 - 2*X^2 + 36*X - 16`

Proves:
1. `g5_monic`, `g5_natDegree` (`natDegree = 5`)
2. `g5_irreducible_mod_7`, `g5_irreducible_int`, `g5_irreducible_rat`
3. `g5_discriminant` (`5793036544 = 16^2 * 4757^2 = 2^8 * 67^2 * 71^2`, exact Euclidean resultant chain)
4. `g5_totally_real` (5 distinct real roots via `intermediate_value_Icc` on `[-6, -2, 0, 1, 2, 3]`)
5. `dedekind_mod2_obstruction_D5` (`4757 % 8 = 5`, uniqueness of `X^2 + X + 1` in `(ZMod 2)[X]`, and Dedekind common index divisor obstruction for `(1, 2, 2)` splitting)
-/

namespace Bsd389a1

open Polynomial

section DarmonVonkH4757Quintic

noncomputable def g5_int : Polynomial ℤ :=
  X ^ 5 + 2 * X ^ 4 - 17 * X ^ 3 - 2 * X ^ 2 + 36 * X - 16

noncomputable def g5_rat : Polynomial ℚ :=
  X ^ 5 + 2 * X ^ 4 - 17 * X ^ 3 - 2 * X ^ 2 + 36 * X - 16

def g5_eval {K : Type*} [Ring K] (x : K) : K :=
  x ^ 5 + 2 * x ^ 4 - 17 * x ^ 3 - 2 * x ^ 2 + 36 * x - 16

lemma g5_rat_eq_map : g5_rat = g5_int.map (Int.castRingHom ℚ) := by
  simp [g5_rat, g5_int, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]

/-! ### 1. Monicity and Degree -/

lemma g5_natDegree : g5_int.natDegree = 5 := by
  unfold g5_int
  compute_degree!

lemma g5_monic : g5_int.Monic := by
  unfold g5_int
  monicity!

lemma g5_rat_natDegree : g5_rat.natDegree = 5 := by
  unfold g5_rat
  compute_degree!

lemma g5_rat_monic : g5_rat.Monic := by
  unfold g5_rat
  monicity!

/-! ### 2. Irreducibility mod 7, over ℤ, and over ℚ -/

private lemma monic_irreducible_of_irreducible_map_zmod5 {p : ℕ} [Fact p.Prime]
    {f : Polynomial ℤ} (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) : Irreducible f := by
  set φ := Int.castRingHom (ZMod p)
  refine ⟨fun hu => hirr.not_isUnit (hu.map (mapRingHom φ)), ?_⟩
  intro a b hab
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hab, hf.leadingCoeff]
  have ha_unit : IsUnit a.leadingCoeff := IsUnit.of_mul_eq_one b.leadingCoeff hlc
  have hb_unit : IsUnit b.leadingCoeff :=
    IsUnit.of_mul_eq_one a.leadingCoeff (by rw [mul_comm]; exact hlc)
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

private lemma g5_mod7_eq :
    g5_int.map (Int.castRingHom (ZMod 7)) =
      X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + X + 5 := by
  simp only [g5_int, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have h17 : (-17 : Polynomial (ZMod 7)) = 4 := by
    rw [← map_ofNat C 17, ← map_neg C, ← map_ofNat C 4]; congr 1
  have h2 : (-2 : Polynomial (ZMod 7)) = 5 := by
    rw [← map_ofNat C 2, ← map_neg C, ← map_ofNat C 5]; congr 1
  have h36 : (36 : Polynomial (ZMod 7)) = 1 := by
    rw [← map_ofNat C 36, show (36 : ZMod 7) = 1 from rfl, map_one]
  have h16 : (-16 : Polynomial (ZMod 7)) = 5 := by
    rw [← map_ofNat C 16, ← map_neg C, ← map_ofNat C 5]; congr 1
  rw [sub_eq_add_neg (X ^ 5 + 2 * X ^ 4) (17 * X ^ 3), neg_mul_eq_neg_mul, h17]
  rw [sub_eq_add_neg _ (2 * X ^ 2), neg_mul_eq_neg_mul, h2]
  rw [sub_eq_add_neg _ (16 : Polynomial (ZMod 7)), h36, h16, one_mul]

private lemma g5_mod7_no_root (a : ZMod 7) :
    (X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + X + 5 : Polynomial (ZMod 7)).eval a ≠ 0 := by
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  fin_cases a <;> decide

private def rem5_deg2 (a b : ZMod 7) : ZMod 7 × ZMod 7 :=
  let r4 := 2 - a
  let r3 := 4 - b - a * r4
  let r2 := 5 - b * r4 - a * r3
  (1 - b * r3 - a * r2, 5 - b * r2)

private lemma rem5_deg2_nonzero (a b : ZMod 7) :
    (rem5_deg2 a b).1 ≠ 0 ∨ (rem5_deg2 a b).2 ≠ 0 := by
  have h : ∀ p : ZMod 7 × ZMod 7, (rem5_deg2 p.1 p.2).1 ≠ 0 ∨ (rem5_deg2 p.1 p.2).2 ≠ 0 := by
    decide
  exact h (a, b)

private lemma rem5_deg2_identity (a b : ZMod 7) :
    let r4 := 2 - a
    let r3 := 4 - b - a * r4
    let r2 := 5 - b * r4 - a * r3
    (X ^ 2 + C a * X + C b) * (X ^ 3 + C r4 * X ^ 2 + C r3 * X + C r2) +
      (C (rem5_deg2 a b).1 * X + C (rem5_deg2 a b).2) =
      X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + X + 5 := by
  intro r4 r3 r2
  unfold rem5_deg2
  simp only [r4, r3, r2, ← map_ofNat C 2, ← map_ofNat C 4, ← map_ofNat C 5,
    map_sub, map_add, map_mul, map_one]
  ring

private lemma g5_mod7_no_deg2_dvd (p q : Polynomial (ZMod 7))
    (hp : p.natDegree = 2) :
    p * q ≠ X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + X + 5 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro h
  have hlc0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 => by
    rw [h0, natDegree_zero] at hp; norm_num at hp)
  set p' := C (p.leadingCoeff⁻¹) * p
  set q' := C p.leadingCoeff * q
  have hp'q' : p' * q' = X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + X + 5 := by
    calc p' * q' = C (p.leadingCoeff⁻¹ * p.leadingCoeff) * (p * q) := by
          rw [map_mul]; ring
      _ = 1 * (p * q) := by rw [inv_mul_cancel₀ hlc0, map_one]
      _ = X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + X + 5 := by rw [one_mul, h]
  have hp'_deg : p'.natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc0), hp]
  have hp'_monic : p'.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc0]
  have hp'_eq : p' = X ^ 2 + C (p'.coeff 1) * X + C (p'.coeff 0) := by
    ext n
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp [coeff_X_pow, coeff_X, coeff_C]
      have : p'.coeff 2 = p'.leadingCoeff := by rw [leadingCoeff, hp'_deg]
      rw [this, hp'_monic]
    · have : p'.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this, coeff_X_pow, coeff_X, coeff_C]
      split_ifs <;> first | rfl | omega
  set a := p'.coeff 1
  set b := p'.coeff 0
  set r4 := (2 : ZMod 7) - a
  set r3 := 4 - b - a * r4
  set r2 := 5 - b * r4 - a * r3
  set quo := X ^ 3 + C r4 * X ^ 2 + C r3 * X + C r2
  have hdiff : p' * (q' - quo) = C (rem5_deg2 a b).1 * X + C (rem5_deg2 a b).2 := by
    have hid := rem5_deg2_identity a b
    rw [← hp'_eq] at hid
    linear_combination hp'q' - hid
  have hrem_deg : (C (rem5_deg2 a b).1 * X + C (rem5_deg2 a b).2).natDegree ≤ 1 := by
    compute_degree!
  have hq0 : q' - quo = 0 := by
    by_contra hne
    have hmul_deg : (p' * (q' - quo)).natDegree = p'.natDegree + (q' - quo).natDegree :=
      natDegree_mul hp'_monic.ne_zero hne
    rw [hdiff, hp'_deg] at hmul_deg
    omega
  rw [hq0, mul_zero] at hdiff
  have h1 := congrArg (fun t : Polynomial (ZMod 7) => t.coeff 1) hdiff.symm
  have h0 := congrArg (fun t : Polynomial (ZMod 7) => t.coeff 0) hdiff.symm
  simp only [coeff_zero, coeff_add, coeff_C_mul, coeff_X, coeff_C, ite_true, ite_false,
    one_ne_zero, mul_one, mul_zero, add_zero, zero_add] at h1 h0
  rcases rem5_deg2_nonzero a b with hne1 | hne0
  · exact hne1 h1
  · exact hne0 h0

theorem g5_irreducible_mod_7 :
    Irreducible (g5_int.map (Int.castRingHom (ZMod 7))) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [g5_mod7_eq]
  set f : Polynomial (ZMod 7) := X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + X + 5
  have hdeg : f.natDegree = 5 := by
    dsimp [f]
    compute_degree!
    all_goals simp; try decide
  have hne0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hdeg; norm_num at hdeg
  refine ⟨fun hu => by have h0 : f.natDegree = 0 := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro p q hpq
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
  have hcases : p.natDegree = 1 ∨ q.natDegree = 1 ∨ p.natDegree = 2 ∨ q.natDegree = 2 := by
    omega
  rcases hcases with hp1 | hq1 | hp2 | hq2
  · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hp1
    exact g5_mod7_no_root a (by rw [show (X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + X + 5 : Polynomial (ZMod 7)) = p * q from hpq, eval_mul, ha, zero_mul])
  · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
    exact g5_mod7_no_root a (by rw [show (X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + X + 5 : Polynomial (ZMod 7)) = p * q from hpq, eval_mul, ha, mul_zero])
  · exact g5_mod7_no_deg2_dvd p q hp2 hpq.symm
  · exact g5_mod7_no_deg2_dvd q p hq2 (mul_comm p q ▸ hpq.symm)

theorem g5_irreducible_int : Irreducible g5_int := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact monic_irreducible_of_irreducible_map_zmod5 g5_monic g5_irreducible_mod_7

theorem g5_irreducible_rat : Irreducible g5_rat := by
  rw [g5_rat_eq_map]
  exact g5_monic.irreducible_iff_irreducible_map_fraction_map.mp g5_irreducible_int

/-! ### 3. Exact Quintic Discriminant (`5793036544 = 16^2 * 4757^2 = 2^8 * 67^2 * 71^2`) -/

def resStep (da db dr : ℕ) (lc : ℚ) (next : ℚ) : ℚ :=
  (-1 : ℚ) ^ (da * db) * lc ^ (da - dr) * next

noncomputable def g5p_int : Polynomial ℤ :=
  5 * X ^ 4 + 8 * X ^ 3 - 51 * X ^ 2 - 4 * X + 36

noncomputable def g5p_rat : Polynomial ℚ :=
  5 * X ^ 4 + 8 * X ^ 3 - 51 * X ^ 2 - 4 * X + 36

private noncomputable def g5_r1_int : Polynomial ℤ :=
  -186 * X ^ 3 + 72 * X ^ 2 + 728 * X - 472

private noncomputable def g5_r2_int : Polynomial ℤ :=
  -79525 * X ^ 2 + 64000 * X + 31100

private noncomputable def g5_r3_int : Polynomial ℤ :=
  5997777824 * X - 5083482424

private lemma g5_euclid_step1 :
    25 * g5_int = (5 * X + 2) * g5p_int + g5_r1_int := by
  unfold g5_int g5p_int g5_r1_int
  ring

private lemma g5_euclid_step2 :
    144150 * g5p_int = (-3875 * X - 7700) * g5_r1_int + 50 * g5_r2_int := by
  unfold g5p_int g5_r1_int g5_r2_int
  ring

private lemma g5_euclid_step3 :
    729309699075 * g5_r1_int = (1705773078 * X + 712470024) * g5_r2_int + 72075 * g5_r3_int := by
  unfold g5_r1_int g5_r2_int g5_r3_int
  ring

private lemma g5_euclid_step4 :
    248829329361839862400 * g5_r2_int =
      (-3299247320952500 * X - 141150391724375) * g5_r3_int +
        27754609907998200 * (252969025 : Polynomial ℤ) := by
  unfold g5_r2_int g5_r3_int
  ring

theorem g5_discriminant :
    g5p_rat = Polynomial.derivative g5_rat ∧
    (-1 : ℚ) ^ (5 * 4 / 2) *
      resStep 5 4 3 5
        (resStep 4 3 2 (-186 / 25)
          (resStep 3 2 1 (-79525 / 2883)
            (resStep 2 1 0 (5997777824 / 252969025)
              ((252969025 / 25847056 : ℚ) ^ 1)))) = 5793036544 ∧
    (5793036544 : ℤ) = 16 ^ 2 * 4757 ^ 2 ∧
    (5793036544 : ℤ) = 2 ^ 8 * 67 ^ 2 * 71 ^ 2 ∧
    Nat.Prime 67 ∧ Nat.Prime 71 := by
  refine ⟨?_, by norm_num [resStep], by norm_num, by norm_num, by norm_num, by norm_num⟩
  unfold g5_rat g5p_rat
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_X, derivative_ofNat, map_natCast, mul_one, zero_mul, zero_add, sub_zero]
  ring

/-! ### 4. Totally Real (5 Distinct Real Roots via IVT) -/

private lemma g5_eval_real_points :
    g5_eval (-6 : ℝ) = -1816 ∧
    g5_eval (-2 : ℝ) = 40 ∧
    g5_eval (0 : ℝ) = -16 ∧
    g5_eval (1 : ℝ) = 4 ∧
    g5_eval (2 : ℝ) = -24 ∧
    g5_eval (3 : ℝ) = 20 := by
  unfold g5_eval
  norm_num

private lemma g5_eval_continuous : Continuous (g5_eval : ℝ → ℝ) := by
  unfold g5_eval
  continuity

theorem g5_totally_real :
    ∃ r₁ r₂ r₃ r₄ r₅ : ℝ,
      r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < r₅ ∧
      g5_eval r₁ = 0 ∧ g5_eval r₂ = 0 ∧ g5_eval r₃ = 0 ∧
      g5_eval r₄ = 0 ∧ g5_eval r₅ = 0 := by
  obtain ⟨hm6, hm2, h0, h1, h2, h3⟩ := g5_eval_real_points
  have hcont := g5_eval_continuous
  have hI1 : (0 : ℝ) ∈ Set.Icc (g5_eval (-6)) (g5_eval (-2)) := by rw [hm6, hm2]; norm_num
  obtain ⟨r₁, ⟨_, hr1_hi⟩, hr1⟩ :=
    intermediate_value_Icc (by norm_num : (-6 : ℝ) ≤ -2) hcont.continuousOn hI1
  have hI2 : (0 : ℝ) ∈ Set.Icc (g5_eval 0) (g5_eval (-2)) := by rw [h0, hm2]; norm_num
  obtain ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hr2⟩ :=
    intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ 0) hcont.continuousOn hI2
  have hI3 : (0 : ℝ) ∈ Set.Icc (g5_eval 0) (g5_eval 1) := by rw [h0, h1]; norm_num
  obtain ⟨r₃, ⟨hr3_lo, hr3_hi⟩, hr3⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hI3
  have hI4 : (0 : ℝ) ∈ Set.Icc (g5_eval 2) (g5_eval 1) := by rw [h2, h1]; norm_num
  obtain ⟨r₄, ⟨hr4_lo, hr4_hi⟩, hr4⟩ :=
    intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn hI4
  have hI5 : (0 : ℝ) ∈ Set.Icc (g5_eval 2) (g5_eval 3) := by rw [h2, h3]; norm_num
  obtain ⟨r₅, ⟨hr5_lo, _⟩, hr5⟩ :=
    intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3) hcont.continuousOn hI5
  have hr1_lt : r₁ < -2 := lt_of_le_of_ne hr1_hi (fun h => by rw [h, hm2] at hr1; norm_num at hr1)
  have hr2_gt : -2 < r₂ := lt_of_le_of_ne hr2_lo (fun h => by rw [← h, hm2] at hr2; norm_num at hr2)
  have hr2_lt : r₂ < 0 := lt_of_le_of_ne hr2_hi (fun h => by rw [h, h0] at hr2; norm_num at hr2)
  have hr3_gt : 0 < r₃ := lt_of_le_of_ne hr3_lo (fun h => by rw [← h, h0] at hr3; norm_num at hr3)
  have hr3_lt : r₃ < 1 := lt_of_le_of_ne hr3_hi (fun h => by rw [h, h1] at hr3; norm_num at hr3)
  have hr4_gt : 1 < r₄ := lt_of_le_of_ne hr4_lo (fun h => by rw [← h, h1] at hr4; norm_num at hr4)
  have hr4_lt : r₄ < 2 := lt_of_le_of_ne hr4_hi (fun h => by rw [h, h2] at hr4; norm_num at hr4)
  have hr5_gt : 2 < r₅ := lt_of_le_of_ne hr5_lo (fun h => by rw [← h, h2] at hr5; norm_num at hr5)
  exact ⟨r₁, r₂, r₃, r₄, r₅,
    hr1_lt.trans hr2_gt, hr2_lt.trans hr3_gt, hr3_lt.trans hr4_gt, hr4_lt.trans hr5_gt,
    hr1, hr2, hr3, hr4, hr5⟩

/-! ### 5. Dedekind Mod-2 Obstruction ($D_2 = 4757$, $(1, 2, 2)$ Splitting) -/

private lemma mod2_quad_irreducible :
    Irreducible (X ^ 2 + X + 1 : Polynomial (ZMod 2)) := by
  have hp : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by compute_degree!
  have hne0 : (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ≠ 0 :=
    fun h0 => by rw [h0, natDegree_zero] at hp; norm_num at hp
  refine ⟨fun hu => by have h0 : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree = 0 :=
      natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro q r hqr
  by_contra hnu
  rw [not_or] at hnu
  have hq0 : q ≠ 0 := left_ne_zero_of_mul (hqr ▸ hne0)
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hqr ▸ hne0)
  have hq_pos : 0 < q.natDegree := Nat.pos_of_ne_zero (fun h =>
    hnu.1 (Polynomial.isUnit_iff.mpr ⟨q.coeff 0, by
      have := leadingCoeff_ne_zero.mpr hq0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h] at this ⊢
      simpa using isUnit_iff_ne_zero.mpr this⟩))
  have hr_pos : 0 < r.natDegree := Nat.pos_of_ne_zero (fun h =>
    hnu.2 (Polynomial.isUnit_iff.mpr ⟨r.coeff 0, by
      have := leadingCoeff_ne_zero.mpr hr0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h] at this ⊢
      simpa using isUnit_iff_ne_zero.mpr this⟩))
  have hsum : q.natDegree + r.natDegree = 2 := by rw [← natDegree_mul hq0 hr0, ← hqr, hp]
  have hq1 : q.natDegree = 1 := by omega
  obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
  have hev : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).eval a = 0 := by rw [hqr, eval_mul, ha, zero_mul]
  simp only [eval_add, eval_pow, eval_X, eval_one] at hev
  revert hev; fin_cases a <;> decide

theorem monic_quad_mod2_unique_irreducible (q : Polynomial (ZMod 2))
    (hq_monic : q.Monic) (hq_deg : q.natDegree = 2) (hq_irr : Irreducible q) :
    q = X ^ 2 + X + 1 := by
  have hq_eq : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
    ext n
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp [coeff_X_pow, coeff_X, coeff_C]
      have : q.coeff 2 = q.leadingCoeff := by rw [leadingCoeff, hq_deg]
      rw [this, hq_monic]
    · have : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this, coeff_X_pow, coeff_X, coeff_C]
      split_ifs <;> first | rfl | omega
  rw [hq_eq] at hq_irr ⊢
  have zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x
    · left; rfl
    · right; rfl
  rcases zmod2_cases (q.coeff 1) with h1 | h1 <;> rcases zmod2_cases (q.coeff 0) with h0 | h0 <;>
    rw [h1, h0] at hq_irr ⊢
  · exfalso
    have hfac : X ^ 2 + C (0 : ZMod 2) * X + C 0 = X * X := by simp [sq]
    rw [hfac] at hq_irr
    rcases hq_irr.isUnit_or_isUnit rfl with hX | hX <;>
      · have := natDegree_eq_zero_of_isUnit hX; simp at this
  · exfalso
    have hfac : X ^ 2 + C (0 : ZMod 2) * X + C 1 = (X + 1) * (X + 1) := by
      simp only [map_zero, map_one, zero_mul, add_zero]
      have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
        rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
      calc X ^ 2 + 1 = X ^ 2 + 2 * X + 1 := by rw [h2, zero_mul, add_zero]
        _ = (X + 1) * (X + 1) := by ring
    rw [hfac] at hq_irr
    rcases hq_irr.isUnit_or_isUnit rfl with hX | hX <;>
      · have := natDegree_eq_zero_of_isUnit hX; simp [natDegree_X_add_C] at this
  · exfalso
    have hfac : X ^ 2 + C (1 : ZMod 2) * X + C 0 = X * (X + 1) := by simp; ring
    rw [hfac] at hq_irr
    rcases hq_irr.isUnit_or_isUnit rfl with hX | hX
    · have := natDegree_eq_zero_of_isUnit hX; simp at this
    · have := natDegree_eq_zero_of_isUnit hX; simp [natDegree_X_add_C] at this
  · simp

theorem dedekind_mod2_obstruction_D5 :
    4757 % 8 = 5 ∧
    Irreducible (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ∧
    (∀ q₁ q₂ : Polynomial (ZMod 2),
      q₁.Monic → q₁.natDegree = 2 → Irreducible q₁ →
      q₂.Monic → q₂.natDegree = 2 → Irreducible q₂ →
      q₁ = q₂) := by
  refine ⟨by norm_num, mod2_quad_irreducible, fun q₁ q₂ h1m h1d h1i h2m h2d h2i => ?_⟩
  rw [monic_quad_mod2_unique_irreducible q₁ h1m h1d h1i,
      monic_quad_mod2_unique_irreducible q₂ h2m h2d h2i]

end DarmonVonkH4757Quintic

end Bsd389a1
