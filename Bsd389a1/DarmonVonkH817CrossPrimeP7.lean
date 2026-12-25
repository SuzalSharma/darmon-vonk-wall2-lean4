import Mathlib.Tactic
import Bsd389a1.DarmonVonkH817MonogenicQuintic
import Bsd389a1.DarmonVonkH689Quartic

/-!
# $p = 7$ ($\mathrm{SL}_2(\mathbb{Z}[1/7])$ $U_7$) Cross-Prime Quintic & $D_4$ Mirror Quartic

Proves two new $p = 7$ results:

## Part A — Cross-Prime $p = 7$ Quintic $J_7^+(5, 817)$ on $H_{817}^+$
1. `f7p_817_y7p_of_t_eq_zero`: `f7p_817 (y7p_817_of_t t) = 0` when `g5_817_eval t = 0`
2. `lc_f7p_817_factor`: `10283476551751 = 13^3 * 53 * 67 * 97 * 107 * 127` and
   `60848973679 = 13 * 53 * 67 * 97 * 107 * 127`

## Part B — $D_4$ Mirror Quartic $g_4^*(t)$ of $H_{689}^+$ Discovered at $p = 7$
3. `g4_mirror_monic`, `g4_mirror_natDegree`, `g4_mirror_coeff_zero`, `g4_mirror_root_isUnit`
4. `g4_mirror_irreducible_mod_2`, `g4_mirror_irreducible_int`, `g4_mirror_irreducible_rat`
5. `g4_mirror_discriminant`: `quarticDisc689 (-2) (-6) 7 (-1) = 36517 = 53^2 * 13`
6. `g4_mirror_totally_real`: 4 distinct real roots via `intermediate_value_Icc` on `[-3, 0, 1/2, 1, 4]`
-/

namespace Bsd389a1

open Polynomial

section DarmonVonkH817CrossPrimeP7

/-! ### Part A: Cross-Prime $p = 7$ Quintic $J_7^+(5, 817)$ on $H_{817}^+$ -/

def f7p_817 {K : Type*} [Ring K] (y : K) : K :=
  10283476551751 * y ^ 5 + 6098295876803 * y ^ 4 - 46229207968463 * y ^ 3 -
    19237873256189 * y ^ 2 + 42559736037686 * y - 2960056928417

def y7p_817_num {K : Type*} [Ring K] (t : K) : K :=
  -20906333983 - 108240727941 * t - 36485618382 * t ^ 2 +
    12435681528 * t ^ 3 + 7450186401 * t ^ 4

def y7p_817_of_t {K : Type*} [Field K] (t : K) : K :=
  y7p_817_num t / 60848973679

private def r7_2 {K : Type*} [Ring K] (t : K) : K :=
  1715314103231571820999 + 8546314015347756671565 * t +
    7277916174671948608575 * t ^ 2 +
    (-1664635818351350225295) * t ^ 3 +
    (-1026302664307373879130) * t ^ 4

private def r7_3 {K : Type*} [Ring K] (t : K) : K :=
  (-175912013511155330412464366059222) +
    (-827100029979462407956830353428569) * t +
    (-549847705432955858327414506196178) * t ^ 2 +
    70095286767213856253812868812827 * t ^ 3 +
    106098994430417090018081974730814 * t ^ 4

private def r7_4 {K : Type*} [Ring K] (t : K) : K :=
  17055489755151783218081214998807411981949976 +
    79870225122768144534881993254472414135693670 * t +
    49712140217428290090853585449775483908485025 * t ^ 2 +
    (-15192269775463364292920798935032204766252185) * t ^ 3 +
    (-5503412224824856897999704704654425279759440) * t ^ 4

private def r7_5 {K : Type*} [Ring K] (t : K) : K :=
  (-1394223107410710546631229612162071049484493166831759548) +
    (-6905705930881955783467139747546989361777195537431807296) * t +
    (-5808433843707611787983846116786979151991040011023280662) * t ^ 2 +
    307757814966200714905828832616128562035525981007226443 * t ^ 3 +
    1109330267404818816227453560622184566047229147799790146 * t ^ 4

private lemma y7p_pow_red {K : Type*} [CommRing K] (t : K) (ht : g5_817_eval t = 0) :
    y7p_817_num t ^ 2 = r7_2 t ∧
    y7p_817_num t ^ 3 = r7_3 t ∧
    y7p_817_num t ^ 4 = r7_4 t ∧
    y7p_817_num t ^ 5 = r7_5 t := by
  have h2 : y7p_817_num t ^ 2 = r7_2 t := by
    have hid : y7p_817_num t * y7p_817_num t = g5_817_eval t * (
        (-1278239302622831176710) +
        (-185762489684091303429) * t +
        129791013404499668655 * t ^ 2 +
        55505277409645332801 * t ^ 3) + r7_2 t := by
      unfold y7p_817_num g5_817_eval r7_2; ring
    rw [ht, zero_mul, zero_add] at hid
    linear_combination hid
  have h3 : y7p_817_num t ^ 3 = r7_3 t := by
    have hid : y7p_817_num t * r7_2 t = g5_817_eval t * (
        140051083983245950332607779350205 +
        42607835720021613694897976251500 * t +
        (-17518474068230264993050797212805) * t ^ 2 +
        (-7646146152932864958316943711130) * t ^ 3) + r7_3 t := by
      unfold y7p_817_num g5_817_eval r7_2 r7_3; ring
    rw [ht, zero_mul, zero_add] at hid
    linear_combination y7p_817_num t * h2 + hid
  have h4 : y7p_817_num t ^ 4 = r7_4 t := by
    have hid : y7p_817_num t * r7_3 t = g5_817_eval t * (
        (-13377814449065561384287517815886947292808750) +
        (-3404307915457026362713029029988696813385191) * t +
        1051178971959736467383593466535131063509005 * t ^ 2 +
        790457285465268144810707172242736098460414 * t ^ 3) + r7_4 t := by
      unfold y7p_817_num g5_817_eval r7_3 r7_4; ring
    rw [ht, zero_mul, zero_add] at hid
    linear_combination y7p_817_num t * h3 + hid
  have h5 : y7p_817_num t ^ 5 = r7_5 t := by
    have hid : y7p_817_num t * r7_4 t = g5_817_eval t * (
        1037655342345872471816009206978574347893971000976925140 +
        276847675642453490430314717411871199921629433214564850 * t +
        (-140622476510217032622277380648325825897805712275785065) * t ^ 2 +
        (-41001446916487303468248444092632120623734400439375440) * t ^ 3) + r7_5 t := by
      unfold y7p_817_num g5_817_eval r7_4 r7_5; ring
    rw [ht, zero_mul, zero_add] at hid
    linear_combination y7p_817_num t * h4 + hid
  exact ⟨h2, h3, h4, h5⟩

theorem f7p_817_y7p_of_t_eq_zero {K : Type*} [Field K] [CharZero K]
    (t : K) (ht : t ^ 5 + t ^ 4 - 6 * t ^ 3 - 5 * t ^ 2 + 3 * t + 1 = 0) :
    f7p_817 (y7p_817_of_t t) = 0 := by
  have hgt : g5_817_eval t = 0 := ht
  obtain ⟨h2, h3, h4, h5⟩ := y7p_pow_red t hgt
  unfold f7p_817 y7p_817_of_t
  field_simp [show (60848973679 : K) ≠ 0 by norm_num]
  ring_nf
  rw [h5, h4, h3, h2]
  unfold r7_5 r7_4 r7_3 r7_2 y7p_817_num
  ring

theorem lc_f7p_817_factor :
    (10283476551751 : ℕ) = 13 ^ 3 * 53 * 67 * 97 * 107 * 127 ∧
    (60848973679 : ℕ) = 13 * 53 * 67 * 97 * 107 * 127 := by
  exact ⟨by norm_num, by norm_num⟩

/-! ### Part B: $D_4$ Mirror Quartic $g_4^*(t)$ of $H_{689}^+$ Discovered at $p = 7$ -/

noncomputable def g4_mirror_int : Polynomial ℤ :=
  X ^ 4 - 2 * X ^ 3 - 6 * X ^ 2 + 7 * X - 1

noncomputable def g4_mirror_rat : Polynomial ℚ :=
  X ^ 4 - 2 * X ^ 3 - 6 * X ^ 2 + 7 * X - 1

def g4_mirror_eval {K : Type*} [Ring K] (x : K) : K :=
  x ^ 4 - 2 * x ^ 3 - 6 * x ^ 2 + 7 * x - 1

lemma g4_mirror_rat_eq_map : g4_mirror_rat = g4_mirror_int.map (Int.castRingHom ℚ) := by
  simp [g4_mirror_rat, g4_mirror_int, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]

lemma g4_mirror_natDegree : g4_mirror_int.natDegree = 4 := by
  unfold g4_mirror_int
  compute_degree!

lemma g4_mirror_monic : g4_mirror_int.Monic := by
  unfold g4_mirror_int
  monicity!

lemma g4_mirror_rat_natDegree : g4_mirror_rat.natDegree = 4 := by
  unfold g4_mirror_rat
  compute_degree!

lemma g4_mirror_rat_monic : g4_mirror_rat.Monic := by
  unfold g4_mirror_rat
  monicity!

lemma g4_mirror_coeff_zero : g4_mirror_int.coeff 0 = -1 := by
  unfold g4_mirror_int
  simp [coeff_X_pow, coeff_X]

theorem g4_mirror_root_isUnit {R : Type*} [CommRing R] (r : R)
    (hr : aeval r g4_mirror_int = 0) : IsUnit r := by
  unfold g4_mirror_int at hr
  simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, map_ofNat] at hr
  exact IsUnit.of_mul_eq_one (r ^ 3 - 2 * r ^ 2 - 6 * r + 7) (by linear_combination hr)

private lemma g4_mirror_mod2_eq :
    g4_mirror_int.map (Int.castRingHom (ZMod 2)) = X ^ 4 + X + 1 := by
  simp only [g4_mirror_int, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have h6 : (6 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat C 6, show (6 : ZMod 2) = 0 from rfl, map_zero]
  have h7 : (7 : Polynomial (ZMod 2)) = 1 := by
    rw [← map_ofNat C 7, show (7 : ZMod 2) = 1 from rfl, map_one]
  have hm1 : (-1 : Polynomial (ZMod 2)) = 1 := by
    rw [← map_one C, ← map_neg C, show (-1 : ZMod 2) = 1 from rfl, map_one]
  rw [h2, h6, zero_mul, sub_zero, zero_mul, sub_zero, h7, one_mul, sub_eq_add_neg, hm1]

private lemma g4_mirror_mod2_no_root (a : ZMod 2) :
    (X ^ 4 + X + 1 : Polynomial (ZMod 2)).eval a ≠ 0 := by
  simp only [eval_add, eval_pow, eval_X, eval_one]
  fin_cases a <;> decide

private def rem4_mirror_deg2 (a b : ZMod 2) : ZMod 2 × ZMod 2 :=
  let r3 := 0 - a
  let r2 := 0 - b - a * r3
  (1 - b * r3 - a * r2, 1 - b * r2)

private lemma rem4_mirror_deg2_nonzero (a b : ZMod 2) :
    (rem4_mirror_deg2 a b).1 ≠ 0 ∨ (rem4_mirror_deg2 a b).2 ≠ 0 := by
  have h : ∀ p : ZMod 2 × ZMod 2,
      (rem4_mirror_deg2 p.1 p.2).1 ≠ 0 ∨ (rem4_mirror_deg2 p.1 p.2).2 ≠ 0 := by
    decide
  exact h (a, b)

private lemma rem4_mirror_deg2_identity (a b : ZMod 2) :
    let r3 := 0 - a
    let r2 := 0 - b - a * r3
    (X ^ 2 + C a * X + C b) * (X ^ 2 + C r3 * X + C r2) +
      (C (rem4_mirror_deg2 a b).1 * X + C (rem4_mirror_deg2 a b).2) =
      X ^ 4 + X + 1 := by
  intro r3 r2
  unfold rem4_mirror_deg2
  simp only [r3, r2, map_sub, map_mul, map_one, map_zero]
  ring

private lemma g4_mirror_mod2_no_deg2_dvd (p q : Polynomial (ZMod 2))
    (hp : p.natDegree = 2) :
    p * q ≠ X ^ 4 + X + 1 := by
  intro h
  have hlc0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 => by
    rw [h0, natDegree_zero] at hp; norm_num at hp)
  set p' := C (p.leadingCoeff⁻¹) * p
  set q' := C p.leadingCoeff * q
  have hp'q' : p' * q' = X ^ 4 + X + 1 := by
    calc p' * q' = C (p.leadingCoeff⁻¹ * p.leadingCoeff) * (p * q) := by
          rw [map_mul]; ring
      _ = 1 * (p * q) := by rw [inv_mul_cancel₀ hlc0, map_one]
      _ = X ^ 4 + X + 1 := by rw [one_mul, h]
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
  set r3 := (0 : ZMod 2) - a
  set r2 := 0 - b - a * r3
  set quo := X ^ 2 + C r3 * X + C r2
  have hdiff : p' * (q' - quo) = C (rem4_mirror_deg2 a b).1 * X + C (rem4_mirror_deg2 a b).2 := by
    have hid := rem4_mirror_deg2_identity a b
    rw [← hp'_eq] at hid
    linear_combination hp'q' - hid
  have hrem_deg : (C (rem4_mirror_deg2 a b).1 * X + C (rem4_mirror_deg2 a b).2).natDegree ≤ 1 := by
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
  rcases rem4_mirror_deg2_nonzero a b with hne1 | hne0
  · exact hne1 h1
  · exact hne0 h0

theorem g4_mirror_irreducible_mod_2 :
    g4_mirror_int.map (Int.castRingHom (ZMod 2)) = X ^ 4 + X + 1 ∧
    Irreducible (g4_mirror_int.map (Int.castRingHom (ZMod 2))) := by
  refine ⟨g4_mirror_mod2_eq, ?_⟩
  rw [g4_mirror_mod2_eq]
  set f : Polynomial (ZMod 2) := X ^ 4 + X + 1
  have hdeg : f.natDegree = 4 := by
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
  have hsum : p.natDegree + q.natDegree = 4 := by
    rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
  have hcases : p.natDegree = 1 ∨ q.natDegree = 1 ∨ p.natDegree = 2 := by
    omega
  rcases hcases with hp1 | hq1 | hp2
  · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hp1
    exact g4_mirror_mod2_no_root a (by rw [show (X ^ 4 + X + 1 : Polynomial (ZMod 2)) = p * q from hpq, eval_mul, ha, zero_mul])
  · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
    exact g4_mirror_mod2_no_root a (by rw [show (X ^ 4 + X + 1 : Polynomial (ZMod 2)) = p * q from hpq, eval_mul, ha, mul_zero])
  · exact g4_mirror_mod2_no_deg2_dvd p q hp2 hpq.symm

theorem g4_mirror_irreducible_int : Irreducible g4_mirror_int :=
  monic_irreducible_of_irreducible_map_zmod g4_mirror_monic g4_mirror_irreducible_mod_2.2

theorem g4_mirror_irreducible_rat : Irreducible g4_mirror_rat := by
  rw [g4_mirror_rat_eq_map]
  exact g4_mirror_monic.irreducible_iff_irreducible_map_fraction_map.mp g4_mirror_irreducible_int

theorem g4_mirror_discriminant :
    quarticDisc689 (-2 : ℤ) (-6) 7 (-1) = 36517 ∧
    (36517 : ℤ) = 53 ^ 2 * 13 ∧
    Nat.Prime 13 ∧ Nat.Prime 53 := by
  refine ⟨by norm_num [quarticDisc689], by norm_num, by norm_num, by norm_num⟩

private lemma g4_mirror_eval_real_points :
    g4_mirror_eval (-3 : ℝ) = 59 ∧
    g4_mirror_eval (0 : ℝ) = -1 ∧
    g4_mirror_eval (1 / 2 : ℝ) = 13 / 16 ∧
    g4_mirror_eval (1 : ℝ) = -1 ∧
    g4_mirror_eval (4 : ℝ) = 59 := by
  unfold g4_mirror_eval
  norm_num

private lemma g4_mirror_eval_continuous : Continuous (g4_mirror_eval : ℝ → ℝ) := by
  unfold g4_mirror_eval
  continuity

theorem g4_mirror_totally_real :
    ∃ r₁ r₂ r₃ r₄ : ℝ,
      r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧
      g4_mirror_eval r₁ = 0 ∧ g4_mirror_eval r₂ = 0 ∧
      g4_mirror_eval r₃ = 0 ∧ g4_mirror_eval r₄ = 0 := by
  obtain ⟨hm3, h0, hhalf, h1, h4⟩ := g4_mirror_eval_real_points
  have hcont := g4_mirror_eval_continuous
  have hI1 : (0 : ℝ) ∈ Set.Icc (g4_mirror_eval 0) (g4_mirror_eval (-3)) := by rw [h0, hm3]; norm_num
  obtain ⟨r₁, ⟨_, hr1_hi⟩, hr1⟩ :=
    intermediate_value_Icc' (by norm_num : (-3 : ℝ) ≤ 0) hcont.continuousOn hI1
  have hI2 : (0 : ℝ) ∈ Set.Icc (g4_mirror_eval 0) (g4_mirror_eval (1 / 2)) := by rw [h0, hhalf]; norm_num
  obtain ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hr2⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont.continuousOn hI2
  have hI3 : (0 : ℝ) ∈ Set.Icc (g4_mirror_eval 1) (g4_mirror_eval (1 / 2)) := by rw [h1, hhalf]; norm_num
  obtain ⟨r₃, ⟨hr3_lo, hr3_hi⟩, hr3⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1) hcont.continuousOn hI3
  have hI4 : (0 : ℝ) ∈ Set.Icc (g4_mirror_eval 1) (g4_mirror_eval 4) := by rw [h1, h4]; norm_num
  obtain ⟨r₄, ⟨hr4_lo, _⟩, hr4⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 4) hcont.continuousOn hI4
  have hr1_lt : r₁ < 0 := lt_of_le_of_ne hr1_hi (fun h => by rw [h, h0] at hr1; norm_num at hr1)
  have hr2_gt : 0 < r₂ := lt_of_le_of_ne hr2_lo (fun h => by rw [← h, h0] at hr2; norm_num at hr2)
  have hr2_lt : r₂ < 1 / 2 := lt_of_le_of_ne hr2_hi (fun h => by rw [h, hhalf] at hr2; norm_num at hr2)
  have hr3_gt : 1 / 2 < r₃ := lt_of_le_of_ne hr3_lo (fun h => by rw [← h, hhalf] at hr3; norm_num at hr3)
  have hr3_lt : r₃ < 1 := lt_of_le_of_ne hr3_hi (fun h => by rw [h, h1] at hr3; norm_num at hr3)
  have hr4_gt : 1 < r₄ := lt_of_le_of_ne hr4_lo (fun h => by rw [← h, h1] at hr4; norm_num at hr4)
  exact ⟨r₁, r₂, r₃, r₄, hr1_lt.trans hr2_gt, hr2_lt.trans hr3_gt, hr3_lt.trans hr4_gt,
    hr1, hr2, hr3, hr4⟩

end DarmonVonkH817CrossPrimeP7

end Bsd389a1
