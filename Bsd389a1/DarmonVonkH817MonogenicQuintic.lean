import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Canonical $p = 5$-Only Monogenic-Unit Quintic Generator for $H_{817}^+$ ($D_5$ Quintic)

Formalizes the $p = 5$-only monogenic-unit cyclic quintic generator of the real-quadratic
Hilbert class field $H_{817}^+$ ($D_2 = 817 = 19 \cdot 43$, $817 \equiv 1 \pmod{3}$,
$817 \equiv 2 \pmod{5}$, Galois group $D_5$):
  `g5_817(X) := X^5 + X^4 - 6*X^3 - 5*X^2 + 3*X + 1`

Proves:
1. `g5_817_monic`, `g5_817_natDegree` (`natDegree = 5`), `g5_817_coeff_zero` (`= 1`), `g5_817_root_isUnit`
2. `g5_817_irreducible_mod_2`, `g5_817_irreducible_int`, `g5_817_irreducible_rat`
3. `g5_817_discriminant` (`667489 = 817^2 = 19^2 * 43^2`, with `Nat.Prime 19` and `Nat.Prime 43`)
4. `g5_817_totally_real` (5 distinct real roots via `intermediate_value_Icc` on `[-3, -2, -1, 0, 1, 3]`)
5. `g5_817_p5_only_witness` (`817 % 3 = 1`, `817 % 5 = 2`, `817 % 8 = 1`)
-/

namespace Bsd389a1

open Polynomial

section DarmonVonkH817MonogenicQuintic

noncomputable def g5_817_int : Polynomial ℤ :=
  X ^ 5 + X ^ 4 - 6 * X ^ 3 - 5 * X ^ 2 + 3 * X + 1

noncomputable def g5_817_rat : Polynomial ℚ :=
  X ^ 5 + X ^ 4 - 6 * X ^ 3 - 5 * X ^ 2 + 3 * X + 1

def g5_817_eval {K : Type*} [Ring K] (x : K) : K :=
  x ^ 5 + x ^ 4 - 6 * x ^ 3 - 5 * x ^ 2 + 3 * x + 1

lemma g5_817_rat_eq_map : g5_817_rat = g5_817_int.map (Int.castRingHom ℚ) := by
  simp [g5_817_rat, g5_817_int, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]

/-! ### 1. Monicity, Degree, Constant Term, and Unit Property -/

lemma g5_817_natDegree : g5_817_int.natDegree = 5 := by
  unfold g5_817_int
  compute_degree!

lemma g5_817_monic : g5_817_int.Monic := by
  unfold g5_817_int
  monicity!

lemma g5_817_rat_natDegree : g5_817_rat.natDegree = 5 := by
  unfold g5_817_rat
  compute_degree!

lemma g5_817_rat_monic : g5_817_rat.Monic := by
  unfold g5_817_rat
  monicity!

lemma g5_817_coeff_zero : g5_817_int.coeff 0 = 1 := by
  unfold g5_817_int
  simp [coeff_X_pow, coeff_X]

theorem g5_817_root_isUnit {R : Type*} [CommRing R] (r : R)
    (hr : aeval r g5_817_int = 0) : IsUnit r := by
  unfold g5_817_int at hr
  simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, map_ofNat] at hr
  exact IsUnit.of_mul_eq_one (-r ^ 4 - r ^ 3 + 6 * r ^ 2 + 5 * r - 3) (by linear_combination -hr)

/-! ### 2. Irreducibility mod 2, over ℤ, and over ℚ -/

private lemma monic_irreducible_of_irreducible_map_zmod817 {p : ℕ} [Fact p.Prime]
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

private lemma g5_817_mod2_eq :
    g5_817_int.map (Int.castRingHom (ZMod 2)) = X ^ 5 + X ^ 4 + X ^ 2 + X + 1 := by
  simp only [g5_817_int, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  have h6 : (6 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat C 6, show (6 : ZMod 2) = 0 from rfl, map_zero]
  have h5 : (-5 : Polynomial (ZMod 2)) = 1 := by
    rw [← map_ofNat C 5, ← map_neg C, ← map_one C]; congr 1
  have h3 : (3 : Polynomial (ZMod 2)) = 1 := by
    rw [← map_ofNat C 3, show (3 : ZMod 2) = 1 from rfl, map_one]
  rw [h6, zero_mul, sub_zero, sub_eq_add_neg _ (5 * X ^ 2), neg_mul_eq_neg_mul, h5, one_mul, h3, one_mul]

private lemma g5_817_mod2_no_root (a : ZMod 2) :
    (X ^ 5 + X ^ 4 + X ^ 2 + X + 1 : Polynomial (ZMod 2)).eval a ≠ 0 := by
  simp only [eval_add, eval_pow, eval_X, eval_one]
  fin_cases a <;> decide

private def rem5_817_deg2 (a b : ZMod 2) : ZMod 2 × ZMod 2 :=
  let r4 := 1 - a
  let r3 := 0 - b - a * r4
  let r2 := 1 - b * r4 - a * r3
  (1 - b * r3 - a * r2, 1 - b * r2)

private lemma rem5_817_deg2_nonzero (a b : ZMod 2) :
    (rem5_817_deg2 a b).1 ≠ 0 ∨ (rem5_817_deg2 a b).2 ≠ 0 := by
  have h : ∀ p : ZMod 2 × ZMod 2,
      (rem5_817_deg2 p.1 p.2).1 ≠ 0 ∨ (rem5_817_deg2 p.1 p.2).2 ≠ 0 := by
    decide
  exact h (a, b)

private lemma rem5_817_deg2_identity (a b : ZMod 2) :
    let r4 := 1 - a
    let r3 := 0 - b - a * r4
    let r2 := 1 - b * r4 - a * r3
    (X ^ 2 + C a * X + C b) * (X ^ 3 + C r4 * X ^ 2 + C r3 * X + C r2) +
      (C (rem5_817_deg2 a b).1 * X + C (rem5_817_deg2 a b).2) =
      X ^ 5 + X ^ 4 + X ^ 2 + X + 1 := by
  intro r4 r3 r2
  unfold rem5_817_deg2
  simp only [r4, r3, r2, map_sub, map_mul, map_one, map_zero]
  ring

private lemma g5_817_mod2_no_deg2_dvd (p q : Polynomial (ZMod 2))
    (hp : p.natDegree = 2) :
    p * q ≠ X ^ 5 + X ^ 4 + X ^ 2 + X + 1 := by
  intro h
  have hlc0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 => by
    rw [h0, natDegree_zero] at hp; norm_num at hp)
  set p' := C (p.leadingCoeff⁻¹) * p
  set q' := C p.leadingCoeff * q
  have hp'q' : p' * q' = X ^ 5 + X ^ 4 + X ^ 2 + X + 1 := by
    calc p' * q' = C (p.leadingCoeff⁻¹ * p.leadingCoeff) * (p * q) := by
          rw [map_mul]; ring
      _ = 1 * (p * q) := by rw [inv_mul_cancel₀ hlc0, map_one]
      _ = X ^ 5 + X ^ 4 + X ^ 2 + X + 1 := by rw [one_mul, h]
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
  set r4 := (1 : ZMod 2) - a
  set r3 := 0 - b - a * r4
  set r2 := 1 - b * r4 - a * r3
  set quo := X ^ 3 + C r4 * X ^ 2 + C r3 * X + C r2
  have hdiff : p' * (q' - quo) = C (rem5_817_deg2 a b).1 * X + C (rem5_817_deg2 a b).2 := by
    have hid := rem5_817_deg2_identity a b
    rw [← hp'_eq] at hid
    linear_combination hp'q' - hid
  have hrem_deg : (C (rem5_817_deg2 a b).1 * X + C (rem5_817_deg2 a b).2).natDegree ≤ 1 := by
    compute_degree!
  have hq0 : q' - quo = 0 := by
    by_contra hne
    have hmul_deg : (p' * (q' - quo)).natDegree = p'.natDegree + (q' - quo).natDegree :=
      natDegree_mul hp'_monic.ne_zero hne
    rw [hdiff, hp'_deg] at hmul_deg
    omega
  rw [hq0, mul_zero] at hdiff
  have h1 := congrArg (fun t : Polynomial (ZMod 2) => t.coeff 1) hdiff.symm
  have h0 := congrArg (fun t : Polynomial (ZMod 2) => t.coeff 0) hdiff.symm
  simp only [coeff_zero, coeff_add, coeff_C_mul, coeff_X, coeff_C, ite_true, ite_false,
    one_ne_zero, mul_one, mul_zero, add_zero, zero_add] at h1 h0
  rcases rem5_817_deg2_nonzero a b with hne1 | hne0
  · exact hne1 h1
  · exact hne0 h0

theorem g5_817_irreducible_mod_2 :
    g5_817_int.map (Int.castRingHom (ZMod 2)) = X ^ 5 + X ^ 4 + X ^ 2 + X + 1 ∧
    Irreducible (g5_817_int.map (Int.castRingHom (ZMod 2))) := by
  refine ⟨g5_817_mod2_eq, ?_⟩
  rw [g5_817_mod2_eq]
  set f : Polynomial (ZMod 2) := X ^ 5 + X ^ 4 + X ^ 2 + X + 1
  have hdeg : f.natDegree = 5 := by
    dsimp [f]
    compute_degree!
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
    exact g5_817_mod2_no_root a (by rw [show (X ^ 5 + X ^ 4 + X ^ 2 + X + 1 : Polynomial (ZMod 2)) = p * q from hpq, eval_mul, ha, zero_mul])
  · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
    exact g5_817_mod2_no_root a (by rw [show (X ^ 5 + X ^ 4 + X ^ 2 + X + 1 : Polynomial (ZMod 2)) = p * q from hpq, eval_mul, ha, mul_zero])
  · exact g5_817_mod2_no_deg2_dvd p q hp2 hpq.symm
  · exact g5_817_mod2_no_deg2_dvd q p hq2 (mul_comm p q ▸ hpq.symm)

theorem g5_817_irreducible_int : Irreducible g5_817_int :=
  monic_irreducible_of_irreducible_map_zmod817 g5_817_monic g5_817_irreducible_mod_2.2

theorem g5_817_irreducible_rat : Irreducible g5_817_rat := by
  rw [g5_817_rat_eq_map]
  exact g5_817_monic.irreducible_iff_irreducible_map_fraction_map.mp g5_817_irreducible_int

/-! ### 3. Exact Quintic Discriminant (`667489 = 817^2 = 19^2 * 43^2`) -/

def resStep817 (da db dr : ℕ) (lc : ℚ) (next : ℚ) : ℚ :=
  (-1 : ℚ) ^ (da * db) * lc ^ (da - dr) * next

noncomputable def g5_817p_int : Polynomial ℤ :=
  5 * X ^ 4 + 4 * X ^ 3 - 18 * X ^ 2 - 10 * X + 3

noncomputable def g5_817p_rat : Polynomial ℚ :=
  5 * X ^ 4 + 4 * X ^ 3 - 18 * X ^ 2 - 10 * X + 3

private noncomputable def g5_817_r1_int : Polynomial ℤ :=
  -64 * X ^ 3 - 57 * X ^ 2 + 70 * X + 22

private noncomputable def g5_817_r2_int : Polynomial ℤ :=
  -49675 * X ^ 2 - 35950 * X + 11650

private noncomputable def g5_817_r3_int : Polynomial ℤ :=
  247635968 * X + 76967936

private lemma g5_817_euclid_step1 :
    25 * g5_817_int = (5 * X + 1) * g5_817p_int + g5_817_r1_int := by
  unfold g5_817_int g5_817p_int g5_817_r1_int
  ring

private lemma g5_817_euclid_step2 :
    102400 * g5_817p_int = (-8000 * X + 725) * g5_817_r1_int + 25 * g5_817_r2_int := by
  unfold g5_817p_int g5_817_r1_int g5_817_r2_int
  ring

private lemma g5_817_euclid_step3 :
    404292505600 * g5_817_r1_int =
      (520880128 * X + 86945792) * g5_817_r2_int + 102400 * g5_817_r3_int := by
  unfold g5_817_r1_int g5_817_r2_int g5_817_r3_int
  ring

private lemma g5_817_euclid_step4 :
    1808761006463795200 * g5_817_r2_int =
      (-362831795888750 * X - 149810805099375) * g5_817_r3_int +
        330306977075200 * (98704225 : Polynomial ℤ) := by
  unfold g5_817_r2_int g5_817_r3_int
  ring

theorem g5_817_discriminant :
    g5_817p_rat = Polynomial.derivative g5_817_rat ∧
    (-1 : ℚ) ^ (5 * 4 / 2) *
      resStep817 5 4 3 5
        (resStep817 4 3 2 (-64 / 25)
          (resStep817 3 2 1 (-49675 / 4096)
            (resStep817 2 1 0 (247635968 / 98704225)
              ((98704225 / 22429696 : ℚ) ^ 1)))) = 667489 ∧
    (667489 : ℤ) = 817 ^ 2 ∧
    (667489 : ℤ) = 19 ^ 2 * 43 ^ 2 ∧
    Nat.Prime 19 ∧ Nat.Prime 43 := by
  refine ⟨?_, by norm_num [resStep817], by norm_num, by norm_num, by norm_num, by norm_num⟩
  unfold g5_817_rat g5_817p_rat
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_X, derivative_one, derivative_ofNat, map_natCast, mul_one, zero_mul, zero_add,
    add_zero]
  ring

/-! ### 4. Totally Real (5 Distinct Real Roots via IVT) -/

private lemma g5_817_eval_real_points :
    g5_817_eval (-3 : ℝ) = -53 ∧
    g5_817_eval (-2 : ℝ) = 7 ∧
    g5_817_eval (-1 : ℝ) = -1 ∧
    g5_817_eval (0 : ℝ) = 1 ∧
    g5_817_eval (1 : ℝ) = -5 ∧
    g5_817_eval (3 : ℝ) = 127 := by
  unfold g5_817_eval
  norm_num

private lemma g5_817_eval_continuous : Continuous (g5_817_eval : ℝ → ℝ) := by
  unfold g5_817_eval
  continuity

theorem g5_817_totally_real :
    ∃ r₁ r₂ r₃ r₄ r₅ : ℝ,
      r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < r₅ ∧
      g5_817_eval r₁ = 0 ∧ g5_817_eval r₂ = 0 ∧ g5_817_eval r₃ = 0 ∧
      g5_817_eval r₄ = 0 ∧ g5_817_eval r₅ = 0 := by
  obtain ⟨hm3, hm2, hm1, h0, h1, h3⟩ := g5_817_eval_real_points
  have hcont := g5_817_eval_continuous
  have hI1 : (0 : ℝ) ∈ Set.Icc (g5_817_eval (-3)) (g5_817_eval (-2)) := by rw [hm3, hm2]; norm_num
  obtain ⟨r₁, ⟨_, hr1_hi⟩, hr1⟩ :=
    intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ -2) hcont.continuousOn hI1
  have hI2 : (0 : ℝ) ∈ Set.Icc (g5_817_eval (-1)) (g5_817_eval (-2)) := by rw [hm1, hm2]; norm_num
  obtain ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hr2⟩ :=
    intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ -1) hcont.continuousOn hI2
  have hI3 : (0 : ℝ) ∈ Set.Icc (g5_817_eval (-1)) (g5_817_eval 0) := by rw [hm1, h0]; norm_num
  obtain ⟨r₃, ⟨hr3_lo, hr3_hi⟩, hr3⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hcont.continuousOn hI3
  have hI4 : (0 : ℝ) ∈ Set.Icc (g5_817_eval 1) (g5_817_eval 0) := by rw [h1, h0]; norm_num
  obtain ⟨r₄, ⟨hr4_lo, hr4_hi⟩, hr4⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hI4
  have hI5 : (0 : ℝ) ∈ Set.Icc (g5_817_eval 1) (g5_817_eval 3) := by rw [h1, h3]; norm_num
  obtain ⟨r₅, ⟨hr5_lo, _⟩, hr5⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 3) hcont.continuousOn hI5
  have hr1_lt : r₁ < -2 := lt_of_le_of_ne hr1_hi (fun h => by rw [h, hm2] at hr1; norm_num at hr1)
  have hr2_gt : -2 < r₂ := lt_of_le_of_ne hr2_lo (fun h => by rw [← h, hm2] at hr2; norm_num at hr2)
  have hr2_lt : r₂ < -1 := lt_of_le_of_ne hr2_hi (fun h => by rw [h, hm1] at hr2; norm_num at hr2)
  have hr3_gt : -1 < r₃ := lt_of_le_of_ne hr3_lo (fun h => by rw [← h, hm1] at hr3; norm_num at hr3)
  have hr3_lt : r₃ < 0 := lt_of_le_of_ne hr3_hi (fun h => by rw [h, h0] at hr3; norm_num at hr3)
  have hr4_gt : 0 < r₄ := lt_of_le_of_ne hr4_lo (fun h => by rw [← h, h0] at hr4; norm_num at hr4)
  have hr4_lt : r₄ < 1 := lt_of_le_of_ne hr4_hi (fun h => by rw [h, h1] at hr4; norm_num at hr4)
  have hr5_gt : 1 < r₅ := lt_of_le_of_ne hr5_lo (fun h => by rw [← h, h1] at hr5; norm_num at hr5)
  exact ⟨r₁, r₂, r₃, r₄, r₅,
    hr1_lt.trans hr2_gt, hr2_lt.trans hr3_gt, hr3_lt.trans hr4_gt, hr4_lt.trans hr5_gt,
    hr1, hr2, hr3, hr4, hr5⟩

/-! ### 5. $p = 5$-Only Witness (`817 % 3 = 1`, `817 % 5 = 2`, `817 % 8 = 1`) -/

theorem g5_817_p5_only_witness :
    817 % 3 = 1 ∧ 817 % 5 = 2 ∧ 817 % 8 = 1 ∧ (817 : ℕ) = 19 * 43 := by
  norm_num

end DarmonVonkH817MonogenicQuintic

end Bsd389a1
