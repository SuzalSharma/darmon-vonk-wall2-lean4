import Bsd389a1.StarkHeegner19a1D4H145Point

/-!
# Second Non-Abelian $D_4$ Stark–Heegner Point on $E_{19a1}$ over $H_{445}$

Formalizes our second non-abelian $D_4$ Hilbert class field
  `H_{445} = ℚ(√5, √((19 + √5)/2))` ($D = 445 = 5 \cdot 89$, $h = h^+ = 4$, inert at $p = 19$)
and its pure algebraic-integer Stark–Heegner point $P_{D_4}$ and Galois conjugate
$P_{D_4}^\tau$ on Cremona `19a1 : y^2 + y = x^3 + x^2 - 9*x - 15`.
-/

namespace Bsd389a1

open Polynomial

section StarkHeegner19a1D4H445Point

/-! ### 1. $D_4$ Hilbert Class Field Polynomial `f445` -/

noncomputable def f445 : Polynomial ℤ :=
  X ^ 4 - 19 * X ^ 2 + 89

def f445_eval {K : Type*} [Ring K] (x : K) : K :=
  x ^ 4 - 19 * x ^ 2 + 89

lemma f445_monic : f445.Monic := by
  unfold f445
  monicity!

lemma f445_natDegree : f445.natDegree = 4 := by
  unfold f445
  compute_degree!

private lemma monic_irreducible_of_irreducible_map_zmod445 {p : ℕ} [Fact p.Prime]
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

private lemma f445_mod3_eq :
    f445.map (Int.castRingHom (ZMod 3)) = X ^ 4 + 2 * X ^ 2 + 2 := by
  simp only [f445, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have hm19 : (-19 : Polynomial (ZMod 3)) = 2 := by
    rw [neg_eq_iff_add_eq_zero, ← map_ofNat C 19, ← map_ofNat C 2, ← map_add,
      show (19 + 2 : ZMod 3) = 0 from rfl, map_zero]
  have h89 : (89 : Polynomial (ZMod 3)) = 2 := by
    rw [← map_ofNat C 89, ← map_ofNat C 2, show (89 : ZMod 3) = 2 from rfl]
  rw [sub_eq_add_neg, ← neg_mul, hm19, h89]

private lemma f445_mod3_no_root (a : ZMod 3) :
    (X ^ 4 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)).eval a ≠ 0 := by
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  fin_cases a <;> decide

private lemma mod3_quad_factor_check445 (a b c₁ c₀ : ZMod 3) :
    (X ^ 2 + C a * X + C b) * (X ^ 2 + C c₁ * X + C c₀) ≠
      X ^ 4 + 2 * X ^ 2 + 2 := by
  intro h
  have hexp : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c₁ * X + C c₀) =
      X ^ 4 + C (c₁ + a) * X ^ 3 + C (c₀ + a * c₁ + b) * X ^ 2 +
        C (a * c₀ + b * c₁) * X + C (b * c₀) := by
    simp only [map_add, map_mul]
    ring
  have hrhs : (X ^ 4 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)) =
      X ^ 4 + C (2 : ZMod 3) * X ^ 2 + C (2 : ZMod 3) := by
    simp only [map_ofNat]
  rw [hexp, hrhs] at h
  have h3 := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 3) h
  have h2 := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 2) h
  have h1 := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 1) h
  have h0 := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h3 h2 h1 h0
  revert h3 h2 h1 h0
  fin_cases a <;> fin_cases b <;> fin_cases c₁ <;> fin_cases c₀ <;> decide

private lemma f445_mod3_no_deg2_dvd (p q : Polynomial (ZMod 3))
    (hp : p.natDegree = 2) (hq : q.natDegree = 2) :
    p * q ≠ X ^ 4 + 2 * X ^ 2 + 2 := by
  intro hpq
  have hp0 : p ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hp; norm_num at hp
  have hlc_p0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hlc_mul : p.leadingCoeff * q.leadingCoeff = 1 := by
    have := congrArg leadingCoeff hpq
    rw [leadingCoeff_mul] at this
    have hmon : (X ^ 4 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)).Monic := by monicity!
    rw [hmon.leadingCoeff] at this
    exact this
  let c : ZMod 3 := p.leadingCoeff
  have hc_inv : c⁻¹ * c = 1 := inv_mul_cancel₀ hlc_p0
  let p' := C c⁻¹ * p
  let q' := C c * q
  have hpq' : p' * q' = X ^ 4 + 2 * X ^ 2 + 2 := by
    calc
      p' * q' = C (c⁻¹ * c) * (p * q) := by
        simp only [p', q', map_mul]; ring
      _ = p * q := by rw [hc_inv, map_one, one_mul]
      _ = X ^ 4 + 2 * X ^ 2 + 2 := hpq
  have hp'_deg : p'.natDegree = 2 := by
    rw [natDegree_C_mul (inv_ne_zero hlc_p0), hp]
  have hq'_deg : q'.natDegree = 2 := by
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
  exact mod3_quad_factor_check445 _ _ _ _ hpq'

theorem f445_irreducible_mod_3 :
    Irreducible (f445.map (Int.castRingHom (ZMod 3))) := by
  rw [f445_mod3_eq]
  have hdeg : (X ^ 4 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)).natDegree = 4 := by compute_degree!
  set f : Polynomial (ZMod 3) := X ^ 4 + 2 * X ^ 2 + 2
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
      exact f445_mod3_no_root a (by
        rw [show (X ^ 4 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)) = f from rfl,
          hpq, eval_mul, ha, zero_mul])
    · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
      exact f445_mod3_no_root a (by
        rw [show (X ^ 4 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)) = f from rfl,
          hpq, eval_mul, ha, mul_zero])
    · exact f445_mod3_no_deg2_dvd p q hp2 hq2 hpq.symm

theorem f445_irreducible_int : Irreducible f445 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact monic_irreducible_of_irreducible_map_zmod445 f445_monic f445_irreducible_mod_3

theorem f445_irreducible_rat : Irreducible (f445.map (Int.castRingHom ℚ)) :=
  f445_monic.irreducible_iff_irreducible_map_fraction_map.mp f445_irreducible_int

private lemma f445_eval_real_points :
    f445_eval (-4 : ℝ) = 41 ∧
    f445_eval (-3 : ℝ) = -1 ∧
    f445_eval (-2 : ℝ) = 29 ∧
    f445_eval (2 : ℝ) = 29 ∧
    f445_eval (3 : ℝ) = -1 ∧
    f445_eval (4 : ℝ) = 41 := by
  unfold f445_eval
  norm_num

private lemma f445_eval_continuous : Continuous (f445_eval : ℝ → ℝ) := by
  unfold f445_eval
  continuity

theorem f445_totally_real :
    ∃ r₁ r₂ r₃ r₄ : ℝ,
      r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧
      f445_eval r₁ = 0 ∧ f445_eval r₂ = 0 ∧ f445_eval r₃ = 0 ∧ f445_eval r₄ = 0 := by
  obtain ⟨hm4, hm3, hm2, h2, h3, h4⟩ := f445_eval_real_points
  have hcont := f445_eval_continuous
  have hI1 : (0 : ℝ) ∈ Set.Icc (f445_eval (-3)) (f445_eval (-4)) := by
    rw [hm3, hm4]; norm_num
  obtain ⟨r₁, ⟨_, hr1_hi⟩, hr1⟩ :=
    intermediate_value_Icc' (by norm_num : (-4 : ℝ) ≤ -3) hcont.continuousOn hI1
  have hI2 : (0 : ℝ) ∈ Set.Icc (f445_eval (-3)) (f445_eval (-2)) := by
    rw [hm3, hm2]; norm_num
  obtain ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hr2⟩ :=
    intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ -2) hcont.continuousOn hI2
  have hI3 : (0 : ℝ) ∈ Set.Icc (f445_eval 3) (f445_eval 2) := by
    rw [h3, h2]; norm_num
  obtain ⟨r₃, ⟨hr3_lo, hr3_hi⟩, hr3⟩ :=
    intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 3) hcont.continuousOn hI3
  have hI4 : (0 : ℝ) ∈ Set.Icc (f445_eval 3) (f445_eval 4) := by
    rw [h3, h4]; norm_num
  obtain ⟨r₄, ⟨hr4_lo, _⟩, hr4⟩ :=
    intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4) hcont.continuousOn hI4
  have hr1_lt : r₁ < -3 := lt_of_le_of_ne hr1_hi (fun h => by rw [h, hm3] at hr1; norm_num at hr1)
  have hr2_gt : -3 < r₂ := lt_of_le_of_ne hr2_lo (fun h => by rw [← h, hm3] at hr2; norm_num at hr2)
  have hr2_lt : r₂ < 2 := lt_of_le_of_lt hr2_hi (by norm_num)
  have hr3_lt : r₃ < 3 := lt_of_le_of_ne hr3_hi (fun h => by rw [h, h3] at hr3; norm_num at hr3)
  have hr4_gt : 3 < r₄ := lt_of_le_of_ne hr4_lo (fun h => by rw [← h, h3] at hr4; norm_num at hr4)
  exact ⟨r₁, r₂, r₃, r₄, hr1_lt.trans hr2_gt, lt_of_lt_of_le hr2_lt hr3_lo, hr3_lt.trans hr4_gt,
    hr1, hr2, hr3, hr4⟩

theorem f445_discriminant_value :
    16 * 89 * (19 ^ 2 - 4 * 89) ^ 2 = (35600 : ℤ) ∧
    (35600 : ℤ) = 2 ^ 4 * 5 ^ 2 * 89 ∧
    Nat.Prime 89 ∧
    445 = 5 * 89 ∧
    445 % 19 = 8 := by
  norm_num

/-! ### 2. Algebraic-Integer $D_4$ Point $P_{D_4}$ and Conjugate $P_{D_4}^\tau$ on $E_{19a1}$ -/

theorem P_D4_H445_on_E19a1 {K : Type*} [Field K] [CharZero K]
    (s5 r_plus : K) (hs5 : s5 ^ 2 = 5) (hr : r_plus ^ 2 = (19 + s5) / 2) :
    let x : K := 7 + s5
    let y : K := (-1 + ((23 + 5 * s5) / 2) * r_plus) / 2
    y ^ 2 + y = x ^ 3 + x ^ 2 - 9 * x - 15 ∧
      r_plus ^ 4 - 19 * r_plus ^ 2 + 89 = 0 := by
  intro x y
  constructor
  · dsimp only [x, y]
    have h1 : ((-1 + (23 + 5 * s5) / 2 * r_plus) / 2) ^ 2 +
        (-1 + (23 + 5 * s5) / 2 * r_plus) / 2 =
        (((23 + 5 * s5) / 2) ^ 2 * r_plus ^ 2 - 1) / 4 := by ring
    rw [h1, hr]
    have hs5_3 : s5 ^ 3 = 5 * s5 := by linear_combination s5 * hs5
    ring_nf
    rw [hs5_3, hs5]
    ring
  · linear_combination (r_plus ^ 2 - (19 - s5) / 2) * hr + (1 / 4 : K) * hs5

theorem P_D4_H445_tau_on_E19a1 {K : Type*} [Field K] [CharZero K]
    (s5 r_minus : K) (hs5 : s5 ^ 2 = 5) (hr : r_minus ^ 2 = (19 - s5) / 2) :
    let x : K := 7 - s5
    let y : K := (-1 + ((23 - 5 * s5) / 2) * r_minus) / 2
    y ^ 2 + y = x ^ 3 + x ^ 2 - 9 * x - 15 ∧
      r_minus ^ 4 - 19 * r_minus ^ 2 + 89 = 0 := by
  intro x y
  constructor
  · dsimp only [x, y]
    have h1 : ((-1 + (23 - 5 * s5) / 2 * r_minus) / 2) ^ 2 +
        (-1 + (23 - 5 * s5) / 2 * r_minus) / 2 =
        (((23 - 5 * s5) / 2) ^ 2 * r_minus ^ 2 - 1) / 4 := by ring
    rw [h1, hr]
    have hs5_3 : s5 ^ 3 = 5 * s5 := by linear_combination s5 * hs5
    ring_nf
    rw [hs5_3, hs5]
    ring
  · linear_combination (r_minus ^ 2 - (19 + s5) / 2) * hr + (1 / 4 : K) * hs5

theorem P_D4_H445_galois_negation {K : Type*} [Field K] [CharZero K]
    (s5 r_plus : K) :
    let y : K := (-1 + ((23 + 5 * s5) / 2) * r_plus) / 2
    let y' : K := (-1 - ((23 + 5 * s5) / 2) * r_plus) / 2
    y + y' = -1 := by
  intro y y'
  dsimp only [y, y']
  ring

end StarkHeegner19a1D4H445Point

end Bsd389a1
