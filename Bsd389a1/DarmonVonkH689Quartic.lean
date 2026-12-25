import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Canonical Monogenic Quartic Generator for $H_{689}$ ($D_4$ Quartic)

Formalizes the canonical monogenic quartic generator of the real-quadratic Hilbert class field
$H_{689}$ ($D_2 = 689 = 13 \cdot 53$, Galois group $D_4$):
  `g4(X) := X^4 - X^3 - 5*X^2 + X + 1`

Proves:
1. `g4_monic`, `g4_natDegree`, `g4_coeff_zero`, `g4_root_isUnit`
2. `g4_irreducible_mod_2`, `g4_irreducible_int`, `g4_irreducible_rat`
3. `g4_discriminant` (`8957 = 13^2 * 53`, with `Nat.Prime 53`)
4. `g4_totally_real` (4 distinct real roots via `intermediate_value_Icc` on `[-2, -1, 0, 1, 3]`)
5. `g4_frob_witnesses` (explicit factorizations and irreducibility mod 3 and mod 7)
-/

namespace Bsd389a1

open Polynomial

section DarmonVonkH689Quartic

noncomputable def g4_int : Polynomial ℤ :=
  X ^ 4 - X ^ 3 - 5 * X ^ 2 + X + 1

noncomputable def g4_rat : Polynomial ℚ :=
  X ^ 4 - X ^ 3 - 5 * X ^ 2 + X + 1

def g4_eval {K : Type*} [Ring K] (x : K) : K :=
  x ^ 4 - x ^ 3 - 5 * x ^ 2 + x + 1

lemma g4_rat_eq_map : g4_rat = g4_int.map (Int.castRingHom ℚ) := by
  simp [g4_rat, g4_int, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]

/-! ### 1. Monicity, Degree, Constant Term, and Unit Property -/

lemma g4_natDegree : g4_int.natDegree = 4 := by
  unfold g4_int
  compute_degree!

lemma g4_monic : g4_int.Monic := by
  unfold g4_int
  monicity!

lemma g4_rat_natDegree : g4_rat.natDegree = 4 := by
  unfold g4_rat
  compute_degree!

lemma g4_rat_monic : g4_rat.Monic := by
  unfold g4_rat
  monicity!

lemma g4_coeff_zero : g4_int.coeff 0 = 1 := by
  unfold g4_int
  simp [coeff_X_pow]

theorem g4_root_isUnit {R : Type*} [CommRing R] (r : R)
    (hr : aeval r g4_int = 0) : IsUnit r := by
  unfold g4_int at hr
  simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, map_ofNat] at hr
  exact IsUnit.of_mul_eq_one (-r ^ 3 + r ^ 2 + 5 * r - 1) (by linear_combination -hr)

/-! ### 2. Irreducibility mod 2, over ℤ, and over ℚ -/

lemma monic_irreducible_of_irreducible_map_zmod {p : ℕ} [Fact p.Prime]
    {f : Polynomial ℤ} (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) : Irreducible f := by
  set φ := Int.castRingHom (ZMod p)
  have hmap_monic : (f.map φ).Monic := hf.map φ
  have hdeg_eq : (f.map φ).natDegree = f.natDegree := hf.natDegree_map φ
  refine ⟨fun hu => hirr.not_isUnit (hu.map (mapRingHom φ)), ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hf.ne_zero)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hf.ne_zero)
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

private lemma g4_mod2_eq :
    g4_int.map (Int.castRingHom (ZMod 2)) = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  simp only [g4_int, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  have h5 : (5 : Polynomial (ZMod 2)) = 1 := by
    rw [← map_ofNat C 5, show (5 : ZMod 2) = 1 from rfl, map_one]
  have hneg : ∀ p : Polynomial (ZMod 2), -p = p := fun p => by
    have : p + p = 0 := by
      rw [← two_mul, show (2 : Polynomial (ZMod 2)) = 0 from by
        rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero], zero_mul]
    exact neg_eq_iff_add_eq_zero.mpr this
  rw [h5, one_mul, sub_eq_add_neg, sub_eq_add_neg, hneg, hneg]

private lemma g4_mod2_natDegree :
    (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree = 4 := by
  compute_degree!

private lemma g4_mod2_no_root (a : ZMod 2) :
    (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : Polynomial (ZMod 2)).eval a ≠ 0 := by
  simp only [eval_add, eval_pow, eval_X, eval_one]
  fin_cases a <;> decide

private lemma mod2_quad_factor_check (a b c₂ c₁ c₀ : ZMod 2) :
    (X ^ 2 + C a * X + C b) * (C c₂ * X ^ 2 + C c₁ * X + C c₀) ≠
      X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  intro h
  have hexp : (X ^ 2 + C a * X + C b) * (C c₂ * X ^ 2 + C c₁ * X + C c₀) =
      C c₂ * X ^ 4 + C (c₁ + a * c₂) * X ^ 3 + C (c₀ + a * c₁ + b * c₂) * X ^ 2 +
        C (a * c₀ + b * c₁) * X + C (b * c₀) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp] at h
  have h4 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 4) h
  have h3 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 3) h
  have h2 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 2) h
  have h1 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h
  have h0 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one] at h4 h3 h2 h1 h0
  revert h4 h3 h2 h1 h0
  fin_cases a <;> fin_cases b <;> fin_cases c₂ <;> fin_cases c₁ <;> fin_cases c₀ <;> decide

private lemma g4_mod2_no_deg2_dvd (p q : Polynomial (ZMod 2))
    (hp : p.natDegree = 2) (hq : q.natDegree = 2) :
    p * q ≠ X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  have hpm : p.leadingCoeff = 1 := by
    have hne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 => by
      rw [h0, natDegree_zero] at hp; norm_num at hp)
    revert hne; generalize p.leadingCoeff = c; intro hne
    fin_cases c
    · exact absurd rfl hne
    · rfl
  have hp_eq : p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
    ext n
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp [coeff_X_pow, coeff_X, coeff_C]
      have : p.coeff 2 = p.leadingCoeff := by rw [leadingCoeff, hp]
      rw [this, hpm]
    · have : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this, coeff_X_pow, coeff_X, coeff_C]
      split_ifs <;> first | rfl | omega
  have hq_eq : q = C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
    ext n
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp [coeff_X_pow, coeff_X, coeff_C]
    · have : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this, coeff_X_pow, coeff_X, coeff_C]
      split_ifs <;> first | rfl | omega
  rw [hp_eq, hq_eq]
  exact mod2_quad_factor_check _ _ _ _ _

theorem g4_irreducible_mod_2 :
    g4_int.map (Int.castRingHom (ZMod 2)) = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 ∧
    Irreducible (g4_int.map (Int.castRingHom (ZMod 2))) := by
  refine ⟨g4_mod2_eq, ?_⟩
  rw [g4_mod2_eq]
  set f : Polynomial (ZMod 2) := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
  have hdeg : f.natDegree = 4 := g4_mod2_natDegree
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
    have hsum : p.natDegree + q.natDegree = 4 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
    have hcases : p.natDegree = 1 ∨ q.natDegree = 1 ∨ (p.natDegree = 2 ∧ q.natDegree = 2) := by
      omega
    rcases hcases with hp1 | hq1 | ⟨hp2, hq2⟩
    · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hp1
      have : f.eval a = 0 := by rw [hpq, eval_mul, ha, zero_mul]
      exact g4_mod2_no_root a this
    · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
      have : f.eval a = 0 := by rw [hpq, eval_mul, ha, mul_zero]
      exact g4_mod2_no_root a this
    · exact g4_mod2_no_deg2_dvd p q hp2 hq2 hpq.symm

theorem g4_irreducible_int : Irreducible g4_int :=
  monic_irreducible_of_irreducible_map_zmod g4_monic g4_irreducible_mod_2.2

theorem g4_irreducible_rat : Irreducible g4_rat := by
  rw [g4_rat_eq_map]
  exact g4_monic.irreducible_iff_irreducible_map_fraction_map.mp g4_irreducible_int

/-! ### 3. Exact Quartic Discriminant (`8957 = 13^2 * 53`) -/

def quarticDisc689 {R : Type*} [CommRing R] (b c d e : R) : R :=
  256 * e ^ 3 - 192 * b * d * e ^ 2 - 128 * c ^ 2 * e ^ 2 + 144 * c * d ^ 2 * e -
    27 * d ^ 4 + 144 * b ^ 2 * c * e ^ 2 - 6 * b ^ 2 * d ^ 2 * e -
    80 * b * c ^ 2 * d * e + 18 * b * c * d ^ 3 + 16 * c ^ 4 * e -
    4 * c ^ 3 * d ^ 2 - 27 * b ^ 4 * e ^ 2 + 18 * b ^ 3 * c * d * e -
    4 * b ^ 3 * d ^ 3 - 4 * b ^ 2 * c ^ 3 * e + b ^ 2 * c ^ 2 * d ^ 2

theorem g4_discriminant :
    quarticDisc689 (-1 : ℤ) (-5) 1 1 = 8957 ∧
    (8957 : ℤ) = 13 ^ 2 * 53 ∧
    Nat.Prime 53 := by
  refine ⟨by norm_num [quarticDisc689], by norm_num, by norm_num⟩

/-! ### 4. Totally Real (4 Distinct Real Roots via IVT) -/

private lemma g4_eval_real_points :
    g4_eval (-2 : ℝ) = 3 ∧
    g4_eval (-1 : ℝ) = -3 ∧
    g4_eval (0 : ℝ) = 1 ∧
    g4_eval (1 : ℝ) = -3 ∧
    g4_eval (3 : ℝ) = 13 := by
  unfold g4_eval
  norm_num

private lemma g4_eval_continuous : Continuous (g4_eval : ℝ → ℝ) := by
  unfold g4_eval
  continuity

theorem g4_totally_real :
    ∃ r₁ r₂ r₃ r₄ : ℝ,
      r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧
      g4_eval r₁ = 0 ∧ g4_eval r₂ = 0 ∧ g4_eval r₃ = 0 ∧ g4_eval r₄ = 0 := by
  obtain ⟨hm2, hm1, h0, h1, h3⟩ := g4_eval_real_points
  have hcont := g4_eval_continuous
  have hI1 : (0 : ℝ) ∈ Set.Icc (g4_eval (-1)) (g4_eval (-2)) := by rw [hm1, hm2]; norm_num
  obtain ⟨r₁, ⟨hr1_lo, hr1_hi⟩, hr1⟩ :=
    intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ -1) hcont.continuousOn hI1
  have hI2 : (0 : ℝ) ∈ Set.Icc (g4_eval (-1)) (g4_eval 0) := by rw [hm1, h0]; norm_num
  obtain ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hr2⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hcont.continuousOn hI2
  have hI3 : (0 : ℝ) ∈ Set.Icc (g4_eval 1) (g4_eval 0) := by rw [h1, h0]; norm_num
  obtain ⟨r₃, ⟨hr3_lo, hr3_hi⟩, hr3⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hI3
  have hI4 : (0 : ℝ) ∈ Set.Icc (g4_eval 1) (g4_eval 3) := by rw [h1, h3]; norm_num
  obtain ⟨r₄, ⟨hr4_lo, hr4_hi⟩, hr4⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 3) hcont.continuousOn hI4
  have hr1_lt : r₁ < -1 := lt_of_le_of_ne hr1_hi (fun h => by rw [h, hm1] at hr1; norm_num at hr1)
  have hr2_gt : -1 < r₂ := lt_of_le_of_ne hr2_lo (fun h => by rw [← h, hm1] at hr2; norm_num at hr2)
  have hr2_lt : r₂ < 0 := lt_of_le_of_ne hr2_hi (fun h => by rw [h, h0] at hr2; norm_num at hr2)
  have hr3_gt : 0 < r₃ := lt_of_le_of_ne hr3_lo (fun h => by rw [← h, h0] at hr3; norm_num at hr3)
  have hr3_lt : r₃ < 1 := lt_of_le_of_ne hr3_hi (fun h => by rw [h, h1] at hr3; norm_num at hr3)
  have hr4_gt : 1 < r₄ := lt_of_le_of_ne hr4_lo (fun h => by rw [← h, h1] at hr4; norm_num at hr4)
  exact ⟨r₁, r₂, r₃, r₄, hr1_lt.trans hr2_gt, hr2_lt.trans hr3_gt, hr3_lt.trans hr4_gt,
    hr1, hr2, hr3, hr4⟩

/-! ### 5. Frobenius Witnesses (mod 3 and mod 7) -/

private lemma quad_irreducible_of_no_roots {F : Type*} [Field F]
    (p : Polynomial F) (hp : p.natDegree = 2) (hroots : ∀ a : F, p.eval a ≠ 0) :
    Irreducible p := by
  have hne0 : p ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hp; norm_num at hp
  refine ⟨fun hu => by have h0 : p.natDegree = 0 := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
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
  exact hroots a (by rw [hqr, eval_mul, ha, zero_mul])

theorem g4_frob_witnesses :
    (g4_int.map (Int.castRingHom (ZMod 3)) = (X - 1) * (X + 1) * (X ^ 2 - X - 1) ∧
      Irreducible (X ^ 2 - X - 1 : Polynomial (ZMod 3))) ∧
    (g4_int.map (Int.castRingHom (ZMod 7)) = (X ^ 2 + 2 * X + 3) * (X ^ 2 + 4 * X + 5) ∧
      Irreducible (X ^ 2 + 2 * X + 3 : Polynomial (ZMod 7)) ∧
      Irreducible (X ^ 2 + 4 * X + 5 : Polynomial (ZMod 7))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp only [g4_int, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
    have h5 : (5 : Polynomial (ZMod 3)) = 2 := by
      rw [← map_ofNat C 5, ← map_ofNat C 2, show (5 : ZMod 3) = 2 from rfl]
    rw [h5]
    ring_nf
  · have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    refine quad_irreducible_of_no_roots (X ^ 2 - X - 1 : Polynomial (ZMod 3))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    fin_cases a <;> decide +revert
  · simp only [g4_int, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
    ring_nf
    have hc15 : (15 : Polynomial (ZMod 7)) = 1 := by
      rw [← map_ofNat C 15, show (15 : ZMod 7) = 1 from rfl, map_one]
    have hc6 : (6 : Polynomial (ZMod 7)) = -1 := by
      rw [← map_ofNat C 6, show (6 : ZMod 7) = -1 from rfl, map_neg, map_one]
    have hc16 : (16 : Polynomial (ZMod 7)) = -5 := by
      rw [← map_ofNat C 16, show (16 : ZMod 7) = -5 from rfl, map_neg, map_ofNat]
    have hc22 : (22 : Polynomial (ZMod 7)) = 1 := by
      rw [← map_ofNat C 22, show (22 : ZMod 7) = 1 from rfl, map_one]
    rw [hc15, hc6, hc16, hc22]
    ring
  · have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    refine quad_irreducible_of_no_roots (X ^ 2 + 2 * X + 3 : Polynomial (ZMod 7))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    refine quad_irreducible_of_no_roots (X ^ 2 + 4 * X + 5 : Polynomial (ZMod 7))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert

end DarmonVonkH689Quartic

end Bsd389a1
