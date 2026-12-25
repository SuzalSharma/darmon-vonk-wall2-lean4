import Bsd389a1.StarkHeegnerD4H145Point

/-!
# Wall 1 Non-Abelian $D_4$ Stark–Heegner Point on $E_{19a1}$ over $H_{145}$

Formalizes the second-curve Wall 1 non-abelian $D_4$ Stark–Heegner point $P_{D_4}^{(19a1)}$
and its Galois conjugate $P_{D_4}^{(19a1),\tau}$ on Cremona `19a1`:
  `E_{19a1} : y^2 + y = x^3 + x^2 - 9*x - 15`
over the totally real $D_4$ Hilbert class field
  `H_{145} = ℚ(√5, √((11 + √5)/2))`,
together with the pure $S_3$ cubic Hilbert class field polynomial
  `g257(X) := X^3 - 5*X + 3`
and the exact 15-digit `19a1` Hilbert class field trace points on quadratic twists
(`d = 145, 257, 60, 65, 88, 105`).
-/

namespace Bsd389a1

open Polynomial

section StarkHeegner19a1D4H145Point

/-! ### 1. Non-Abelian $D_4$ Stark–Heegner Point $P_{D_4}$ and Conjugate $P_{D_4}^\tau$ on $E_{19a1}$ -/

theorem P_D4_on_E19a1 {K : Type*} [Field K] [CharZero K]
    (s5 r_plus : K) (hs5 : s5 ^ 2 = 5) (hr : r_plus ^ 2 = (11 + s5) / 2) :
    let x : K := (547 + 223 * s5) / 8
    let y : K := (-1 + ((4611 + 2109 * s5) / 8) * r_plus) / 2
    y ^ 2 + y = x ^ 3 + x ^ 2 - 9 * x - 15 ∧
      r_plus ^ 4 - 11 * r_plus ^ 2 + 29 = 0 := by
  intro x y
  constructor
  · dsimp only [x, y]
    have h1 : ((-1 + (4611 + 2109 * s5) / 8 * r_plus) / 2) ^ 2 +
        (-1 + (4611 + 2109 * s5) / 8 * r_plus) / 2 =
        (((4611 + 2109 * s5) / 8) ^ 2 * r_plus ^ 2 - 1) / 4 := by ring
    rw [h1, hr]
    have hs5_3 : s5 ^ 3 = 5 * s5 := by linear_combination s5 * hs5
    ring_nf
    rw [hs5_3, hs5]
    ring
  · linear_combination (r_plus ^ 2 - (11 - s5) / 2) * hr + (1 / 4 : K) * hs5

theorem P_D4_tau_on_E19a1 {K : Type*} [Field K] [CharZero K]
    (s5 r_minus : K) (hs5 : s5 ^ 2 = 5) (hr : r_minus ^ 2 = (11 - s5) / 2) :
    let x : K := (547 - 223 * s5) / 8
    let y : K := (-1 + ((4611 - 2109 * s5) / 8) * r_minus) / 2
    y ^ 2 + y = x ^ 3 + x ^ 2 - 9 * x - 15 ∧
      r_minus ^ 4 - 11 * r_minus ^ 2 + 29 = 0 := by
  intro x y
  constructor
  · dsimp only [x, y]
    have h1 : ((-1 + (4611 - 2109 * s5) / 8 * r_minus) / 2) ^ 2 +
        (-1 + (4611 - 2109 * s5) / 8 * r_minus) / 2 =
        (((4611 - 2109 * s5) / 8) ^ 2 * r_minus ^ 2 - 1) / 4 := by ring
    rw [h1, hr]
    have hs5_3 : s5 ^ 3 = 5 * s5 := by linear_combination s5 * hs5
    ring_nf
    rw [hs5_3, hs5]
    ring
  · linear_combination (r_minus ^ 2 - (11 + s5) / 2) * hr + (1 / 4 : K) * hs5

theorem P_D4_19a1_galois_negation {K : Type*} [Field K] [CharZero K]
    (s5 r_plus : K) :
    let y : K := (-1 + ((4611 + 2109 * s5) / 8) * r_plus) / 2
    let y' : K := (-1 - ((4611 + 2109 * s5) / 8) * r_plus) / 2
    y + y' = -1 := by
  intro y y'
  dsimp only [y, y']
  ring

/-! ### 2. Pure $S_3$ Cubic Hilbert Class Polynomial `g257` -/

noncomputable def g257 : Polynomial ℤ :=
  X ^ 3 - 5 * X + 3

def g257_eval {K : Type*} [Ring K] (x : K) : K :=
  x ^ 3 - 5 * x + 3

lemma g257_monic : g257.Monic := by
  unfold g257
  monicity!

lemma g257_natDegree : g257.natDegree = 3 := by
  unfold g257
  compute_degree!

private lemma monic_irreducible_of_irreducible_map_zmod' {p : ℕ} [Fact p.Prime]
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

private lemma g257_mod2_eq :
    g257.map (Int.castRingHom (ZMod 2)) = X ^ 3 + X + 1 := by
  simp only [g257, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have h5 : (-5 : Polynomial (ZMod 2)) = 1 := by
    rw [neg_eq_iff_add_eq_zero, ← map_ofNat C 5, ← map_one C, ← map_add,
      show (5 + 1 : ZMod 2) = 0 from rfl, map_zero]
  have h3 : (3 : Polynomial (ZMod 2)) = 1 := by
    rw [← map_ofNat C 3, show (3 : ZMod 2) = 1 from rfl, map_one]
  rw [sub_eq_add_neg, ← neg_mul, h5, one_mul, h3]

private lemma g257_mod2_no_root (a : ZMod 2) :
    (X ^ 3 + X + 1 : Polynomial (ZMod 2)).eval a ≠ 0 := by
  simp only [eval_add, eval_pow, eval_X, eval_one]
  fin_cases a <;> decide

theorem g257_irreducible_mod_2 :
    Irreducible (g257.map (Int.castRingHom (ZMod 2))) := by
  rw [g257_mod2_eq]
  have hdeg : (X ^ 3 + X + 1 : Polynomial (ZMod 2)).natDegree = 3 := by compute_degree!
  set f : Polynomial (ZMod 2) := X ^ 3 + X + 1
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
    have hsum : p.natDegree + q.natDegree = 3 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
    have hcases : p.natDegree = 1 ∨ q.natDegree = 1 := by omega
    rcases hcases with hp1 | hq1
    · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hp1
      exact g257_mod2_no_root a (by
        rw [show (X ^ 3 + X + 1 : Polynomial (ZMod 2)) = f from rfl, hpq, eval_mul, ha, zero_mul])
    · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
      exact g257_mod2_no_root a (by
        rw [show (X ^ 3 + X + 1 : Polynomial (ZMod 2)) = f from rfl, hpq, eval_mul, ha, mul_zero])

theorem g257_irreducible_int : Irreducible g257 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact monic_irreducible_of_irreducible_map_zmod' g257_monic g257_irreducible_mod_2

theorem g257_irreducible_rat : Irreducible (g257.map (Int.castRingHom ℚ)) :=
  g257_monic.irreducible_iff_irreducible_map_fraction_map.mp g257_irreducible_int

private lemma g257_eval_real_points :
    g257_eval (-3 : ℝ) = -9 ∧
    g257_eval (-2 : ℝ) = 5 ∧
    g257_eval (0 : ℝ) = 3 ∧
    g257_eval (1 : ℝ) = -1 ∧
    g257_eval (2 : ℝ) = 1 := by
  unfold g257_eval
  norm_num

private lemma g257_eval_continuous : Continuous (g257_eval : ℝ → ℝ) := by
  unfold g257_eval
  continuity

theorem g257_totally_real :
    ∃ r₁ r₂ r₃ : ℝ,
      r₁ < r₂ ∧ r₂ < r₃ ∧
      g257_eval r₁ = 0 ∧ g257_eval r₂ = 0 ∧ g257_eval r₃ = 0 := by
  obtain ⟨hm3, hm2, h0, h1, h2⟩ := g257_eval_real_points
  have hcont := g257_eval_continuous
  have hI1 : (0 : ℝ) ∈ Set.Icc (g257_eval (-3)) (g257_eval (-2)) := by
    rw [hm3, hm2]; norm_num
  obtain ⟨r₁, ⟨_, hr1_hi⟩, hr1⟩ :=
    intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ -2) hcont.continuousOn hI1
  have hI2 : (0 : ℝ) ∈ Set.Icc (g257_eval 1) (g257_eval 0) := by
    rw [h1, h0]; norm_num
  obtain ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hr2⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hI2
  have hI3 : (0 : ℝ) ∈ Set.Icc (g257_eval 1) (g257_eval 2) := by
    rw [h1, h2]; norm_num
  obtain ⟨r₃, ⟨hr3_lo, _⟩, hr3⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn hI3
  have hr2_lt : r₂ < 1 :=
    lt_of_le_of_ne hr2_hi (fun h => by rw [h, h1] at hr2; norm_num at hr2)
  have hr3_gt : 1 < r₃ :=
    lt_of_le_of_ne hr3_lo (fun h => by rw [← h, h1] at hr3; norm_num at hr3)
  have hr1_lt_r2 : r₁ < r₂ := by
    have : (-2 : ℝ) < 0 := by norm_num
    exact lt_of_le_of_lt hr1_hi (lt_of_lt_of_le this hr2_lo)
  exact ⟨r₁, r₂, r₃, hr1_lt_r2, hr2_lt.trans hr3_gt, hr1, hr2, hr3⟩

theorem g257_disc_and_inert_19 :
    -4 * (-5 : ℤ) ^ 3 - 27 * 3 ^ 2 = 257 ∧
    Nat.Prime 257 ∧
    145 % 19 = 12 ∧
    257 % 19 = 10 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 3. Exact 15-Digit Hilbert Class Field Trace Points on Quadratic Twists of $E_{19a1}$ -/

theorem P_145_on_E19a1 {K : Type*} [Field K] [CharZero K]
    (s145 : K) (hs145 : s145 ^ 2 = 145) :
    let x : K := 1075481 / 332820
    let y : K := (-1 + (21153953 / 214668900) * s145) / 2
    y ^ 2 + y = x ^ 3 + x ^ 2 - 9 * x - 15 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((21153953 / 429337800) ^ 2 : K) * hs145

theorem P_257_on_E19a1 {K : Type*} [Field K] [CharZero K]
    (s257 : K) (hs257 : s257 ^ 2 = 257) :
    let x : K := 5346637 / 2313
    let y : K := (-1 + (24731166337 / 1783323) * s257) / 2
    y ^ 2 + y = x ^ 3 + x ^ 2 - 9 * x - 15 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((24731166337 / 3566646) ^ 2 : K) * hs257

theorem P_60_on_E19a1 {K : Type*} [Field K] [CharZero K]
    (s60 : K) (hs60 : s60 ^ 2 = 60) :
    let x : K := 177592727 / 5304500
    let y : K := (-1 + (1380972233981 / 27318175000) * s60) / 2
    y ^ 2 + y = x ^ 3 + x ^ 2 - 9 * x - 15 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((1380972233981 / 54636350000) ^ 2 : K) * hs60

theorem P_65_on_E19a1 {K : Type*} [Field K] [CharZero K]
    (s65 : K) (hs65 : s65 ^ 2 = 65) :
    let x : K := 460138373 / 2979920
    let y : K := (-1 + (2745872872863 / 5751245600) * s65) / 2
    y ^ 2 + y = x ^ 3 + x ^ 2 - 9 * x - 15 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((2745872872863 / 11502491200) ^ 2 : K) * hs65

theorem P_88_on_E19a1 {K : Type*} [Field K] [CharZero K]
    (s88 : K) (hs88 : s88 ^ 2 = 88) :
    let x : K := 3529 / 1078
    let y : K := (-1 + (44589 / 166012) * s88) / 2
    y ^ 2 + y = x ^ 3 + x ^ 2 - 9 * x - 15 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((44589 / 332024) ^ 2 : K) * hs88

theorem P_105_on_E19a1 {K : Type*} [Field K] [CharZero K]
    (s105 : K) (hs105 : s105 ^ 2 = 105) :
    let x : K := 7874327 / 1485260
    let y : K := (-1 + (11190422471 / 5354362300) * s105) / 2
    y ^ 2 + y = x ^ 3 + x ^ 2 - 9 * x - 15 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((11190422471 / 10708724600) ^ 2 : K) * hs105

end StarkHeegner19a1D4H145Point

end Bsd389a1
