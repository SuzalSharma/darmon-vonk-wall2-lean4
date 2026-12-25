import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Wall 1 Non-Abelian $D_4$ Stark–Heegner Point on $E_{11a1}$ over $H_{145}$

Formalizes the Wall 1 non-abelian $D_4$ Stark–Heegner point $P_{D_4}$ and its Galois
conjugate $P_{D_4}^\tau$ on the elliptic curve
  `E_{11a1} : y^2 + y = x^3 - x^2 - 10*x - 20`
over the totally real $D_4$ Hilbert class field
  `H_{145} = ℚ(√5, √((11 + √5)/2))`,
together with the trace point `P_{145} ∈ E_{11a1}^{(145)}(ℚ)` and companion genus point
`P_{305} ∈ E_{11a1}^{(305)}(ℚ)`.

Proves:
1. `f145_monic`, `f145_natDegree`, `f145_irreducible_mod_3`, `f145_irreducible_int`,
   `f145_irreducible_rat`, `f145_totally_real`, `f145_discriminant_value`
2. `P_D4_on_E11a1`, `P_D4_tau_on_E11a1`, `P_D4_galois_negation`
3. `P_145_on_E11a1`, `P_305_on_E11a1`
-/

namespace Bsd389a1

open Polynomial

section StarkHeegnerD4H145Point

/-! ### 1. $D_4$ Hilbert Class Field Polynomial `f145` -/

noncomputable def f145 : Polynomial ℤ :=
  X ^ 4 - 11 * X ^ 2 + 29

def f145_eval {K : Type*} [Ring K] (x : K) : K :=
  x ^ 4 - 11 * x ^ 2 + 29

lemma f145_monic : f145.Monic := by
  unfold f145
  monicity!

lemma f145_natDegree : f145.natDegree = 4 := by
  unfold f145
  compute_degree!

private lemma monic_irreducible_of_irreducible_map_zmod {p : ℕ} [Fact p.Prime]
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

private lemma f145_mod3_eq :
    f145.map (Int.castRingHom (ZMod 3)) = X ^ 4 + X ^ 2 + 2 := by
  simp only [f145, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have h11 : (-11 : Polynomial (ZMod 3)) = 1 := by
    rw [neg_eq_iff_add_eq_zero, ← map_ofNat C 11, ← map_one C, ← map_add,
      show (11 + 1 : ZMod 3) = 0 from rfl, map_zero]
  have h29 : (29 : Polynomial (ZMod 3)) = 2 := by
    rw [← map_ofNat C 29, ← map_ofNat C 2, show (29 : ZMod 3) = 2 from rfl]
  rw [sub_eq_add_neg, ← neg_mul, h11, one_mul, h29]

private lemma f145_mod3_natDegree :
    (X ^ 4 + X ^ 2 + 2 : Polynomial (ZMod 3)).natDegree = 4 := by
  compute_degree!

private lemma f145_mod3_no_root (a : ZMod 3) :
    (X ^ 4 + X ^ 2 + 2 : Polynomial (ZMod 3)).eval a ≠ 0 := by
  simp only [eval_add, eval_pow, eval_X, eval_ofNat]
  fin_cases a <;> decide

private lemma mod3_quad_factor_check (a b c₁ c₀ : ZMod 3) :
    (X ^ 2 + C a * X + C b) * (X ^ 2 + C c₁ * X + C c₀) ≠
      X ^ 4 + X ^ 2 + 2 := by
  intro h
  have hexp : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c₁ * X + C c₀) =
      X ^ 4 + C (c₁ + a) * X ^ 3 + C (c₀ + a * c₁ + b) * X ^ 2 +
        C (a * c₀ + b * c₁) * X + C (b * c₀) := by
    simp only [map_add, map_mul]
    ring
  have hrhs : (X ^ 4 + X ^ 2 + 2 : Polynomial (ZMod 3)) =
      X ^ 4 + X ^ 2 + C (2 : ZMod 3) := rfl
  rw [hexp, hrhs] at h
  have h3 := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 3) h
  have h2 := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 2) h
  have h1 := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 1) h
  have h0 := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h3 h2 h1 h0
  revert h3 h2 h1 h0
  fin_cases a <;> fin_cases b <;> fin_cases c₁ <;> fin_cases c₀ <;> decide

private lemma f145_mod3_no_deg2_dvd (p q : Polynomial (ZMod 3))
    (hp : p.natDegree = 2) (hq : q.natDegree = 2) :
    p * q ≠ X ^ 4 + X ^ 2 + 2 := by
  intro hpq
  have hp0 : p ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hp; norm_num at hp
  have hlc_p0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hlc_mul : p.leadingCoeff * q.leadingCoeff = 1 := by
    have := congrArg leadingCoeff hpq
    rw [leadingCoeff_mul] at this
    have hmon : (X ^ 4 + X ^ 2 + 2 : Polynomial (ZMod 3)).Monic := by monicity!
    rw [hmon.leadingCoeff] at this
    exact this
  let c : ZMod 3 := p.leadingCoeff
  have hc_inv : c⁻¹ * c = 1 := inv_mul_cancel₀ hlc_p0
  let p' := C c⁻¹ * p
  let q' := C c * q
  have hpq' : p' * q' = X ^ 4 + X ^ 2 + 2 := by
    calc
      p' * q' = C (c⁻¹ * c) * (p * q) := by
        simp only [p', q', map_mul]; ring
      _ = p * q := by rw [hc_inv, map_one, one_mul]
      _ = X ^ 4 + X ^ 2 + 2 := hpq
  have hp'_deg : p'.natDegree = 2 := by
    rw [← hp]
    exact natDegree_C_mul (inv_ne_zero hlc_p0)
  have hq'_deg : q'.natDegree = 2 := by
    rw [← hq]
    exact natDegree_C_mul hlc_p0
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
  have hq'_eq : q' = X ^ 2 + C (q'.coeff 1) * X + C (q'.coeff 0) := by
    ext n
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp [coeff_X_pow, coeff_X, coeff_C]
      have : q'.coeff 2 = q'.leadingCoeff := by rw [leadingCoeff, hq'_deg]
      rw [this, hq'_lc]
    · have : q'.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this, coeff_X_pow, coeff_X, coeff_C]
      split_ifs <;> first | rfl | omega
  rw [hp'_eq, hq'_eq] at hpq'
  exact mod3_quad_factor_check _ _ _ _ hpq'

theorem f145_irreducible_mod_3 :
    Irreducible (f145.map (Int.castRingHom (ZMod 3))) := by
  rw [f145_mod3_eq]
  set f : Polynomial (ZMod 3) := X ^ 4 + X ^ 2 + 2
  have hdeg : f.natDegree = 4 := f145_mod3_natDegree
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
      exact f145_mod3_no_root a this
    · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
      have : f.eval a = 0 := by rw [hpq, eval_mul, ha, mul_zero]
      exact f145_mod3_no_root a this
    · exact f145_mod3_no_deg2_dvd p q hp2 hq2 hpq.symm

theorem f145_irreducible_int : Irreducible f145 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact monic_irreducible_of_irreducible_map_zmod f145_monic f145_irreducible_mod_3

theorem f145_irreducible_rat : Irreducible (f145.map (Int.castRingHom ℚ)) :=
  f145_monic.irreducible_iff_irreducible_map_fraction_map.mp f145_irreducible_int

private lemma f145_eval_real_points :
    f145_eval (-3 : ℝ) = 11 ∧
    f145_eval (-5 / 2 : ℝ) = -11 / 16 ∧
    f145_eval (-2 : ℝ) = 1 ∧
    f145_eval (2 : ℝ) = 1 ∧
    f145_eval (5 / 2 : ℝ) = -11 / 16 ∧
    f145_eval (3 : ℝ) = 11 := by
  unfold f145_eval
  norm_num

private lemma f145_eval_continuous : Continuous (f145_eval : ℝ → ℝ) := by
  unfold f145_eval
  continuity

theorem f145_totally_real :
    ∃ r₁ r₂ r₃ r₄ : ℝ,
      r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧
      f145_eval r₁ = 0 ∧ f145_eval r₂ = 0 ∧ f145_eval r₃ = 0 ∧ f145_eval r₄ = 0 := by
  obtain ⟨hm3, hm52, hm2, h2, h52, h3⟩ := f145_eval_real_points
  have hcont := f145_eval_continuous
  have hI1 : (0 : ℝ) ∈ Set.Icc (f145_eval (-5 / 2)) (f145_eval (-3)) := by
    rw [hm52, hm3]; norm_num
  obtain ⟨r₁, ⟨hr1_lo, hr1_hi⟩, hr1⟩ :=
    intermediate_value_Icc' (by norm_num : (-3 : ℝ) ≤ -5 / 2) hcont.continuousOn hI1
  have hI2 : (0 : ℝ) ∈ Set.Icc (f145_eval (-5 / 2)) (f145_eval (-2)) := by
    rw [hm52, hm2]; norm_num
  obtain ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hr2⟩ :=
    intermediate_value_Icc (by norm_num : (-5 / 2 : ℝ) ≤ -2) hcont.continuousOn hI2
  have hI3 : (0 : ℝ) ∈ Set.Icc (f145_eval (5 / 2)) (f145_eval 2) := by
    rw [h52, h2]; norm_num
  obtain ⟨r₃, ⟨hr3_lo, hr3_hi⟩, hr3⟩ :=
    intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 5 / 2) hcont.continuousOn hI3
  have hI4 : (0 : ℝ) ∈ Set.Icc (f145_eval (5 / 2)) (f145_eval 3) := by
    rw [h52, h3]; norm_num
  obtain ⟨r₄, ⟨hr4_lo, hr4_hi⟩, hr4⟩ :=
    intermediate_value_Icc (by norm_num : (5 / 2 : ℝ) ≤ 3) hcont.continuousOn hI4
  have hr1_lt : r₁ < -5 / 2 :=
    lt_of_le_of_ne hr1_hi (fun h => by rw [h, hm52] at hr1; norm_num at hr1)
  have hr2_gt : -5 / 2 < r₂ :=
    lt_of_le_of_ne hr2_lo (fun h => by rw [← h, hm52] at hr2; norm_num at hr2)
  have hr2_lt : r₂ < 2 := lt_of_le_of_lt hr2_hi (by norm_num)
  have hr3_lt : r₃ < 5 / 2 :=
    lt_of_le_of_ne hr3_hi (fun h => by rw [h, h52] at hr3; norm_num at hr3)
  have hr4_gt : 5 / 2 < r₄ :=
    lt_of_le_of_ne hr4_lo (fun h => by rw [← h, h52] at hr4; norm_num at hr4)
  exact ⟨r₁, r₂, r₃, r₄, hr1_lt.trans hr2_gt, lt_of_lt_of_le hr2_lt hr3_lo, hr3_lt.trans hr4_gt,
    hr1, hr2, hr3, hr4⟩

theorem f145_discriminant_value :
    16 * 29 * (11 ^ 2 - 4 * 29) ^ 2 = (11600 : ℤ) ∧
    (11600 : ℤ) = 2 ^ 4 * 5 ^ 2 * 29 ∧
    Nat.Prime 29 ∧
    145 % 11 = 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 2. Non-Abelian $D_4$ Stark–Heegner Point $P_{D_4}$ and Conjugate $P_{D_4}^\tau$ on $E_{11a1}$ -/

theorem P_D4_on_E11a1 {K : Type*} [Field K] [CharZero K]
    (s5 r_plus : K) (hs5 : s5 ^ 2 = 5) (hr : r_plus ^ 2 = (11 + s5) / 2) :
    let x : K := (11 - s5) / 2
    let y : K := (-1 + ((13 - 5 * s5) / 2) * r_plus) / 2
    y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20 ∧
      r_plus ^ 4 - 11 * r_plus ^ 2 + 29 = 0 := by
  intro x y
  constructor
  · dsimp only [x, y]
    linear_combination
      ((169 - 130 * s5 + 25 * s5 ^ 2) / 16) * hr +
      ((5 * s5 + 77) / 8 - (287 - 9 * s5) / 32) * hs5
  · linear_combination (r_plus ^ 2 - (11 - s5) / 2) * hr + (1 / 4 : K) * hs5

theorem P_D4_tau_on_E11a1 {K : Type*} [Field K] [CharZero K]
    (s5 r_minus : K) (hs5 : s5 ^ 2 = 5) (hr : r_minus ^ 2 = (11 - s5) / 2) :
    let x : K := (11 + s5) / 2
    let y : K := (-1 + ((13 + 5 * s5) / 2) * r_minus) / 2
    y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20 ∧
      r_minus ^ 4 - 11 * r_minus ^ 2 + 29 = 0 := by
  intro x y
  constructor
  · dsimp only [x, y]
    linear_combination
      ((169 + 130 * s5 + 25 * s5 ^ 2) / 16) * hr +
      ((-5 * s5 + 77) / 8 - (287 + 9 * s5) / 32) * hs5
  · linear_combination (r_minus ^ 2 - (11 + s5) / 2) * hr + (1 / 4 : K) * hs5

theorem P_D4_galois_negation {K : Type*} [Field K] [CharZero K]
    (s5 r_plus : K) :
    let y : K := (-1 + ((13 - 5 * s5) / 2) * r_plus) / 2
    let y' : K := (-1 - ((13 - 5 * s5) / 2) * r_plus) / 2
    y + y' = -1 := by
  intro y y'
  dsimp only [y, y']
  ring

/-! ### 3. Exact Rational Trace Points `P_145` and `P_305` on Quadratic Twists of $E_{11a1}$ -/

theorem P_145_on_E11a1 {K : Type*} [Field K] [CharZero K]
    (s145 : K) (hs145 : s145 ^ 2 = 145) :
    let x : K := 39989 / 6480
    let y : K := (-1 + (1040879 / 583200) * s145) / 2
    y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((1040879 / 1166400) ^ 2 : K) * hs145

theorem P_305_on_E11a1 {K : Type*} [Field K] [CharZero K]
    (s305 : K) (hs305 : s305 ^ 2 = 305) :
    let x : K := 1389 / 80
    let y : K := (-1 + (6307 / 800) * s305) / 2
    y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((6307 / 1600) ^ 2 : K) * hs305

end StarkHeegnerD4H145Point

end Bsd389a1
