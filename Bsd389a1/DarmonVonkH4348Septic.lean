import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Canonical $p = 5$-Only Cyclic Septic ($D_7$) Generator for $H_{4348}^+$

Formalizes our $p = 5$-only cyclic septic ($D_7$) Hilbert class field generator
for $H_{4348}^+$ ($D_2 = 4348 = 4 \cdot 1087$, invisible to both $p = 3$ and $p = 7$):
  `g7_4348(X) := X^7 + X^6 - 19*X^5 - 25*X^4 + 76*X^3 + 126*X^2 - 16*X - 64`

Proves:
1. `g7_4348_monic`, `g7_4348_natDegree` (`natDegree = 7`)
2. `g7_4348_irreducible_mod_3`, `g7_4348_irreducible_int`, `g7_4348_irreducible_rat`
3. `g7_4348_discriminant` (`2104304440115200 = 160^2 * 4348^3 = 2^16 * 5^2 * 1087^3`, `Nat.Prime 1087`)
4. `g7_4348_totally_real` (7 distinct real roots via `intermediate_value_Icc` on `[-4, -2, -3/2, -5/4, -1, 1, 3, 4]`)
5. `g7_4348_p5_only_witness` (`4348 = 4 * 1087`, `4348 % 3 = 1`, `4348 % 7 = 1`, `4348 % 5 = 3`)
-/

namespace Bsd389a1

open Polynomial

section DarmonVonkH4348Septic

noncomputable def g7_4348_int : Polynomial ℤ :=
  X ^ 7 + X ^ 6 - 19 * X ^ 5 - 25 * X ^ 4 + 76 * X ^ 3 + 126 * X ^ 2 - 16 * X - 64

noncomputable def g7_4348_rat : Polynomial ℚ :=
  X ^ 7 + X ^ 6 - 19 * X ^ 5 - 25 * X ^ 4 + 76 * X ^ 3 + 126 * X ^ 2 - 16 * X - 64

def g7_4348_eval {K : Type*} [Ring K] (x : K) : K :=
  x ^ 7 + x ^ 6 - 19 * x ^ 5 - 25 * x ^ 4 + 76 * x ^ 3 + 126 * x ^ 2 - 16 * x - 64

lemma g7_4348_rat_eq_map : g7_4348_rat = g7_4348_int.map (Int.castRingHom ℚ) := by
  simp [g7_4348_rat, g7_4348_int, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]

/-! ### 1. Monicity and Degree -/

lemma g7_4348_natDegree : g7_4348_int.natDegree = 7 := by
  unfold g7_4348_int
  compute_degree!

lemma g7_4348_monic : g7_4348_int.Monic := by
  unfold g7_4348_int
  monicity!

lemma g7_4348_rat_natDegree : g7_4348_rat.natDegree = 7 := by
  unfold g7_4348_rat
  compute_degree!

lemma g7_4348_rat_monic : g7_4348_rat.Monic := by
  unfold g7_4348_rat
  monicity!

/-! ### 2. Irreducibility mod 3, over ℤ, and over ℚ -/

private lemma monic_irreducible_of_irreducible_map_zmod4348 {p : ℕ} [Fact p.Prime]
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

private lemma g7_4348_mod3_eq :
    g7_4348_int.map (Int.castRingHom (ZMod 3)) =
      X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2 := by
  simp only [g7_4348_int, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have h19 : (-19 : Polynomial (ZMod 3)) = 2 := by
    rw [← map_ofNat C 19, ← map_neg C, ← map_ofNat C 2]; congr 1
  have h25 : (-25 : Polynomial (ZMod 3)) = 2 := by
    rw [← map_ofNat C 25, ← map_neg C, ← map_ofNat C 2]; congr 1
  have h76 : (76 : Polynomial (ZMod 3)) = 1 := by
    rw [← map_ofNat C 76, show (76 : ZMod 3) = 1 from rfl, map_one]
  have h126 : (126 : Polynomial (ZMod 3)) = 0 := by
    rw [← map_ofNat C 126, show (126 : ZMod 3) = 0 from rfl, map_zero]
  have h16 : (-16 : Polynomial (ZMod 3)) = 2 := by
    rw [← map_ofNat C 16, ← map_neg C, ← map_ofNat C 2]; congr 1
  have h64 : (-64 : Polynomial (ZMod 3)) = 2 := by
    rw [← map_ofNat C 64, ← map_neg C, ← map_ofNat C 2]; congr 1
  rw [sub_eq_add_neg (X ^ 7 + X ^ 6) (19 * X ^ 5), neg_mul_eq_neg_mul, h19]
  rw [sub_eq_add_neg _ (25 * X ^ 4), neg_mul_eq_neg_mul, h25]
  rw [h76, one_mul, h126, zero_mul, add_zero]
  rw [sub_eq_add_neg _ (16 * X), neg_mul_eq_neg_mul, h16]
  rw [sub_eq_add_neg _ (64 : Polynomial (ZMod 3)), h64]

private lemma g7_4348_mod3_no_root (a : ZMod 3) :
    (X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2 : Polynomial (ZMod 3)).eval a ≠ 0 := by
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  fin_cases a <;> decide

private def rem7_4348_deg2 (a b : ZMod 3) : ZMod 3 × ZMod 3 :=
  let r5 := 1 - a
  let r4 := 2 - b - a * r5
  let r3 := 2 - b * r5 - a * r4
  let r2 := 1 - b * r4 - a * r3
  let r1 := 0 - b * r3 - a * r2
  (2 - b * r2 - a * r1, 2 - b * r1)

private lemma rem7_4348_deg2_nonzero (a b : ZMod 3) :
    (rem7_4348_deg2 a b).1 ≠ 0 ∨ (rem7_4348_deg2 a b).2 ≠ 0 := by
  have h : ∀ p : ZMod 3 × ZMod 3,
      (rem7_4348_deg2 p.1 p.2).1 ≠ 0 ∨ (rem7_4348_deg2 p.1 p.2).2 ≠ 0 := by
    decide
  exact h (a, b)

private lemma rem7_4348_deg2_identity (a b : ZMod 3) :
    let r5 := 1 - a
    let r4 := 2 - b - a * r5
    let r3 := 2 - b * r5 - a * r4
    let r2 := 1 - b * r4 - a * r3
    let r1 := 0 - b * r3 - a * r2
    (X ^ 2 + C a * X + C b) *
        (X ^ 5 + C r5 * X ^ 4 + C r4 * X ^ 3 + C r3 * X ^ 2 + C r2 * X + C r1) +
      (C (rem7_4348_deg2 a b).1 * X + C (rem7_4348_deg2 a b).2) =
      X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2 := by
  intro r5 r4 r3 r2 r1
  unfold rem7_4348_deg2
  simp only [r5, r4, r3, r2, r1, ← map_ofNat C 2, map_sub, map_mul, map_one, map_zero]
  ring

private lemma g7_4348_mod3_no_deg2_dvd (p q : Polynomial (ZMod 3))
    (hp : p.natDegree = 2) :
    p * q ≠ X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  intro h
  have hlc0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 => by
    rw [h0, natDegree_zero] at hp; norm_num at hp)
  set p' := C (p.leadingCoeff⁻¹) * p
  set q' := C p.leadingCoeff * q
  have hp'q' : p' * q' = X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2 := by
    calc p' * q' = C (p.leadingCoeff⁻¹ * p.leadingCoeff) * (p * q) := by
          rw [map_mul]; ring
      _ = 1 * (p * q) := by rw [inv_mul_cancel₀ hlc0, map_one]
      _ = X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2 := by rw [one_mul, h]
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
  set r5 := (1 : ZMod 3) - a
  set r4 := 2 - b - a * r5
  set r3 := 2 - b * r5 - a * r4
  set r2 := 1 - b * r4 - a * r3
  set r1 := 0 - b * r3 - a * r2
  set quo := X ^ 5 + C r5 * X ^ 4 + C r4 * X ^ 3 + C r3 * X ^ 2 + C r2 * X + C r1
  have hdiff : p' * (q' - quo) = C (rem7_4348_deg2 a b).1 * X + C (rem7_4348_deg2 a b).2 := by
    have hid := rem7_4348_deg2_identity a b
    rw [← hp'_eq] at hid
    linear_combination hp'q' - hid
  have hrem_deg : (C (rem7_4348_deg2 a b).1 * X + C (rem7_4348_deg2 a b).2).natDegree ≤ 1 := by
    compute_degree!
  have hq0 : q' - quo = 0 := by
    by_contra hne
    have hmul_deg : (p' * (q' - quo)).natDegree = p'.natDegree + (q' - quo).natDegree :=
      natDegree_mul hp'_monic.ne_zero hne
    rw [hdiff, hp'_deg] at hmul_deg
    omega
  rw [hq0, mul_zero] at hdiff
  have h1 := congrArg (fun t : Polynomial (ZMod 3) => t.coeff 1) hdiff.symm
  have h0 := congrArg (fun t : Polynomial (ZMod 3) => t.coeff 0) hdiff.symm
  simp only [coeff_zero, coeff_add, coeff_C_mul, coeff_X, coeff_C, ite_true, ite_false,
    one_ne_zero, mul_one, mul_zero, add_zero, zero_add] at h1 h0
  rcases rem7_4348_deg2_nonzero a b with hne1 | hne0
  · exact hne1 h1
  · exact hne0 h0

private def rem7_4348_deg3 (a b c : ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 :=
  let r4 := 1 - a
  let r3 := 2 - b - a * r4
  let r2 := 2 - c - b * r4 - a * r3
  let r1 := 1 - c * r4 - b * r3 - a * r2
  (0 - c * r3 - b * r2 - a * r1, 2 - c * r2 - b * r1, 2 - c * r1)

private lemma rem7_4348_deg3_nonzero (a b c : ZMod 3) :
    (rem7_4348_deg3 a b c).1 ≠ 0 ∨ (rem7_4348_deg3 a b c).2.1 ≠ 0 ∨
      (rem7_4348_deg3 a b c).2.2 ≠ 0 := by
  have h : ∀ p : ZMod 3 × ZMod 3 × ZMod 3,
      (rem7_4348_deg3 p.1 p.2.1 p.2.2).1 ≠ 0 ∨
      (rem7_4348_deg3 p.1 p.2.1 p.2.2).2.1 ≠ 0 ∨
      (rem7_4348_deg3 p.1 p.2.1 p.2.2).2.2 ≠ 0 := by
    decide
  exact h (a, b, c)

private lemma rem7_4348_deg3_identity (a b c : ZMod 3) :
    let r4 := 1 - a
    let r3 := 2 - b - a * r4
    let r2 := 2 - c - b * r4 - a * r3
    let r1 := 1 - c * r4 - b * r3 - a * r2
    (X ^ 3 + C a * X ^ 2 + C b * X + C c) *
        (X ^ 4 + C r4 * X ^ 3 + C r3 * X ^ 2 + C r2 * X + C r1) +
      (C (rem7_4348_deg3 a b c).1 * X ^ 2 + C (rem7_4348_deg3 a b c).2.1 * X +
        C (rem7_4348_deg3 a b c).2.2) =
      X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2 := by
  intro r4 r3 r2 r1
  unfold rem7_4348_deg3
  simp only [r4, r3, r2, r1, ← map_ofNat C 2, map_sub, map_mul, map_one, map_zero]
  ring

private lemma g7_4348_mod3_no_deg3_dvd (p q : Polynomial (ZMod 3))
    (hp : p.natDegree = 3) :
    p * q ≠ X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  intro h
  have hlc0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 => by
    rw [h0, natDegree_zero] at hp; norm_num at hp)
  set p' := C (p.leadingCoeff⁻¹) * p
  set q' := C p.leadingCoeff * q
  have hp'q' : p' * q' = X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2 := by
    calc p' * q' = C (p.leadingCoeff⁻¹ * p.leadingCoeff) * (p * q) := by
          rw [map_mul]; ring
      _ = 1 * (p * q) := by rw [inv_mul_cancel₀ hlc0, map_one]
      _ = X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2 := by rw [one_mul, h]
  have hp'_deg : p'.natDegree = 3 := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc0), hp]
  have hp'_monic : p'.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc0]
  have hp'_eq : p' = X ^ 3 + C (p'.coeff 2) * X ^ 2 + C (p'.coeff 1) * X + C (p'.coeff 0) := by
    ext n
    rcases lt_or_ge n 4 with hn | hn
    · interval_cases n <;> simp [coeff_X_pow, coeff_X, coeff_C]
      have : p'.coeff 3 = p'.leadingCoeff := by rw [leadingCoeff, hp'_deg]
      rw [this, hp'_monic]
    · have : p'.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this, coeff_X_pow, coeff_X, coeff_C]
      split_ifs <;> first | rfl | omega
  set a := p'.coeff 2
  set b := p'.coeff 1
  set c := p'.coeff 0
  set r4 := (1 : ZMod 3) - a
  set r3 := 2 - b - a * r4
  set r2 := 2 - c - b * r4 - a * r3
  set r1 := 1 - c * r4 - b * r3 - a * r2
  set quo := X ^ 4 + C r4 * X ^ 3 + C r3 * X ^ 2 + C r2 * X + C r1
  have hdiff : p' * (q' - quo) =
      C (rem7_4348_deg3 a b c).1 * X ^ 2 + C (rem7_4348_deg3 a b c).2.1 * X +
        C (rem7_4348_deg3 a b c).2.2 := by
    have hid := rem7_4348_deg3_identity a b c
    rw [← hp'_eq] at hid
    linear_combination hp'q' - hid
  have hrem_deg :
      (C (rem7_4348_deg3 a b c).1 * X ^ 2 + C (rem7_4348_deg3 a b c).2.1 * X +
        C (rem7_4348_deg3 a b c).2.2).natDegree ≤ 2 := by
    compute_degree!
  have hq0 : q' - quo = 0 := by
    by_contra hne
    have hmul_deg : (p' * (q' - quo)).natDegree = p'.natDegree + (q' - quo).natDegree :=
      natDegree_mul hp'_monic.ne_zero hne
    rw [hdiff, hp'_deg] at hmul_deg
    omega
  rw [hq0, mul_zero] at hdiff
  have h2 := congrArg (fun t : Polynomial (ZMod 3) => t.coeff 2) hdiff.symm
  have h1 := congrArg (fun t : Polynomial (ZMod 3) => t.coeff 1) hdiff.symm
  have h0 := congrArg (fun t : Polynomial (ZMod 3) => t.coeff 0) hdiff.symm
  simp only [coeff_zero, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
    ite_true, ite_false, one_ne_zero, mul_one, mul_zero, add_zero] at h2 h1 h0
  norm_num at h2 h1 h0
  rcases rem7_4348_deg3_nonzero a b c with hne2 | hne1 | hne0
  · exact hne2 h2
  · exact hne1 h1
  · exact hne0 h0

theorem g7_4348_irreducible_mod_3 :
    Irreducible (g7_4348_int.map (Int.castRingHom (ZMod 3))) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [g7_4348_mod3_eq]
  set f : Polynomial (ZMod 3) := X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2
  have hdeg : f.natDegree = 7 := by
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
  have hsum : p.natDegree + q.natDegree = 7 := by
    rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
  have hcases : p.natDegree = 1 ∨ q.natDegree = 1 ∨
      p.natDegree = 2 ∨ q.natDegree = 2 ∨
      p.natDegree = 3 ∨ q.natDegree = 3 := by
    omega
  rcases hcases with hp1 | hq1 | hp2 | hq2 | hp3 | hq3
  · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hp1
    exact g7_4348_mod3_no_root a (by rw [show (X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2 : Polynomial (ZMod 3)) = p * q from hpq, eval_mul, ha, zero_mul])
  · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
    exact g7_4348_mod3_no_root a (by rw [show (X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2 : Polynomial (ZMod 3)) = p * q from hpq, eval_mul, ha, mul_zero])
  · exact g7_4348_mod3_no_deg2_dvd p q hp2 hpq.symm
  · exact g7_4348_mod3_no_deg2_dvd q p hq2 (mul_comm p q ▸ hpq.symm)
  · exact g7_4348_mod3_no_deg3_dvd p q hp3 hpq.symm
  · exact g7_4348_mod3_no_deg3_dvd q p hq3 (mul_comm p q ▸ hpq.symm)

theorem g7_4348_irreducible_int : Irreducible g7_4348_int := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact monic_irreducible_of_irreducible_map_zmod4348 g7_4348_monic g7_4348_irreducible_mod_3

theorem g7_4348_irreducible_rat : Irreducible g7_4348_rat := by
  rw [g7_4348_rat_eq_map]
  exact g7_4348_monic.irreducible_iff_irreducible_map_fraction_map.mp g7_4348_irreducible_int

/-! ### 3. Exact Septic Discriminant (`2104304440115200 = 160^2 * 4348^3 = 2^16 * 5^2 * 1087^3`) -/

def resStep4348 (da db dr : ℕ) (lc : ℚ) (next : ℚ) : ℚ :=
  (-1 : ℚ) ^ (da * db) * lc ^ (da - dr) * next

noncomputable def g7_4348p_int : Polynomial ℤ :=
  7 * X ^ 6 + 6 * X ^ 5 - 95 * X ^ 4 - 100 * X ^ 3 + 228 * X ^ 2 + 252 * X - 16

noncomputable def g7_4348p_rat : Polynomial ℚ :=
  7 * X ^ 6 + 6 * X ^ 5 - 95 * X ^ 4 - 100 * X ^ 3 + 228 * X ^ 2 + 252 * X - 16

private noncomputable def g7_4348_r1_int : Polynomial ℤ :=
  -272 * X ^ 5 - 430 * X ^ 4 + 2228 * X ^ 3 + 4182 * X ^ 2 - 924 * X - 3120

private noncomputable def g7_4348_r2_int : Polynomial ℤ :=
  -548457 * X ^ 4 - 626514 * X ^ 3 + 2336565 * X ^ 2 + 3494190 * X + 778904

private noncomputable def g7_4348_r3_int : Polynomial ℤ :=
  50342042880 * X ^ 3 + 81054206976 * X ^ 2 - 86456666624 * X - 137369348096

private noncomputable def g7_4348_r4_int : Polynomial ℤ :=
  50498749760609787 * X ^ 2 + 125432402355069082 * X + 76083626325958888

private noncomputable def g7_4348_r5_int : Polynomial ℤ :=
  -27338866320274265600 * X - 36643536938389452800

private lemma g7_4348_euclid_step1 :
    49 * g7_4348_int = (7 * X + 1) * g7_4348p_int + g7_4348_r1_int := by
  unfold g7_4348_int g7_4348p_int g7_4348_r1_int
  ring

private lemma g7_4348_euclid_step2 :
    1812608 * g7_4348p_int = (-46648 * X + 33761) * g7_4348_r1_int + 98 * g7_4348_r2_int := by
  unfold g7_4348p_int g7_4348_r1_int g7_4348_r2_int
  ring

private lemma g7_4348_euclid_step3 :
    37848236567232 * g7_4348_r1_int =
      (18770332672 * X + 8231940736) * g7_4348_r2_int + 906304 * g7_4348_r3_int := by
  unfold g7_4348_r1_int g7_4348_r2_int g7_4348_r3_int
  ring

private lemma g7_4348_euclid_step4 :
    2596138938719349901113600 * g7_4348_r2_int =
      (-28283925173781078165 * X + 13229771697269141378) * g7_4348_r3_int +
        50464315422976 * g7_4348_r4_int := by
  unfold g7_4348_r2_int g7_4348_r3_int g7_4348_r4_int
  ring

private lemma g7_4348_euclid_step5 :
    121211193473138287172906408211182400 * g7_4348_r3_int =
      (120835052912942059669272576000 * X - 105585857813682530941582540800) * g7_4348_r4_int +
        235166918865661111875873600 * g7_4348_r5_int := by
  unfold g7_4348_r3_int g7_4348_r4_int g7_4348_r5_int
  ring

private lemma g7_4348_euclid_step6 :
    310674236738605776833749022830922059788800 * g7_4348_r4_int =
      (-573859221312945317579178004924980276201 * X -
          656222686053006961980114980844462163498) * g7_4348_r5_int +
        1070494440977118267580406181073920000 *
          (-382157705271707998087 : Polynomial ℤ) := by
  unfold g7_4348_r4_int g7_4348_r5_int
  ring

theorem g7_4348_discriminant :
    g7_4348p_rat = Polynomial.derivative g7_4348_rat ∧
    (-1 : ℚ) ^ (7 * 6 / 2) *
      resStep4348 7 6 5 7
        (resStep4348 6 5 4 (-272 / 49)
          (resStep4348 5 4 3 (-548457 / 18496)
            (resStep4348 4 3 2 (16780680960 / 682097689)
              (resStep4348 3 2 1 (16832916586869929 / 317175845995200)
                (resStep4348 2 1 0 (-27338866320274265600 / 1054713078026793003)
                  ((-382157705271707998087 / 276148180021945339684 : ℚ) ^ 1)))))) =
      2104304440115200 ∧
    (2104304440115200 : ℤ) = 160 ^ 2 * 4348 ^ 3 ∧
    (2104304440115200 : ℤ) = 2 ^ 16 * 5 ^ 2 * 1087 ^ 3 ∧
    Nat.Prime 1087 := by
  refine ⟨?_, by norm_num [resStep4348], by norm_num, by norm_num, by norm_num⟩
  unfold g7_4348_rat g7_4348p_rat
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_X, derivative_ofNat, map_natCast, mul_one, zero_mul, zero_add, sub_zero]
  ring

/-! ### 4. Totally Real (7 Distinct Real Roots via IVT) -/

private lemma g7_4348_eval_real_points :
    g7_4348_eval (-4 : ℝ) = -2080 ∧
    g7_4348_eval (-2 : ℝ) = 8 ∧
    g7_4348_eval (-3 / 2 : ℝ) = -125 / 128 ∧
    g7_4348_eval (-5 / 4 : ℝ) = 7079 / 16384 ∧
    g7_4348_eval (-1 : ℝ) = -4 ∧
    g7_4348_eval (1 : ℝ) = 80 ∧
    g7_4348_eval (3 : ℝ) = -652 ∧
    g7_4348_eval (4 : ℝ) = 1376 := by
  unfold g7_4348_eval
  norm_num

private lemma g7_4348_eval_continuous : Continuous (g7_4348_eval : ℝ → ℝ) := by
  unfold g7_4348_eval
  continuity

theorem g7_4348_totally_real :
    ∃ r₁ r₂ r₃ r₄ r₅ r₆ r₇ : ℝ,
      r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < r₅ ∧ r₅ < r₆ ∧ r₆ < r₇ ∧
      g7_4348_eval r₁ = 0 ∧ g7_4348_eval r₂ = 0 ∧ g7_4348_eval r₃ = 0 ∧
      g7_4348_eval r₄ = 0 ∧ g7_4348_eval r₅ = 0 ∧ g7_4348_eval r₆ = 0 ∧
      g7_4348_eval r₇ = 0 := by
  obtain ⟨hm4, hm2, hm3h, hm5q, hm1, h1, h3, h4⟩ := g7_4348_eval_real_points
  have hcont := g7_4348_eval_continuous
  have hI1 : (0 : ℝ) ∈ Set.Icc (g7_4348_eval (-4)) (g7_4348_eval (-2)) := by rw [hm4, hm2]; norm_num
  obtain ⟨r₁, ⟨_, hr1_hi⟩, hr1⟩ :=
    intermediate_value_Icc (by norm_num : (-4 : ℝ) ≤ -2) hcont.continuousOn hI1
  have hI2 : (0 : ℝ) ∈ Set.Icc (g7_4348_eval (-3 / 2)) (g7_4348_eval (-2)) := by rw [hm3h, hm2]; norm_num
  obtain ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hr2⟩ :=
    intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ -3 / 2) hcont.continuousOn hI2
  have hI3 : (0 : ℝ) ∈ Set.Icc (g7_4348_eval (-3 / 2)) (g7_4348_eval (-5 / 4)) := by rw [hm3h, hm5q]; norm_num
  obtain ⟨r₃, ⟨hr3_lo, hr3_hi⟩, hr3⟩ :=
    intermediate_value_Icc (by norm_num : (-3 / 2 : ℝ) ≤ -5 / 4) hcont.continuousOn hI3
  have hI4 : (0 : ℝ) ∈ Set.Icc (g7_4348_eval (-1)) (g7_4348_eval (-5 / 4)) := by rw [hm1, hm5q]; norm_num
  obtain ⟨r₄, ⟨hr4_lo, hr4_hi⟩, hr4⟩ :=
    intermediate_value_Icc' (by norm_num : (-5 / 4 : ℝ) ≤ -1) hcont.continuousOn hI4
  have hI5 : (0 : ℝ) ∈ Set.Icc (g7_4348_eval (-1)) (g7_4348_eval 1) := by rw [hm1, h1]; norm_num
  obtain ⟨r₅, ⟨hr5_lo, hr5_hi⟩, hr5⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont.continuousOn hI5
  have hI6 : (0 : ℝ) ∈ Set.Icc (g7_4348_eval 3) (g7_4348_eval 1) := by rw [h3, h1]; norm_num
  obtain ⟨r₆, ⟨hr6_lo, hr6_hi⟩, hr6⟩ :=
    intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 3) hcont.continuousOn hI6
  have hI7 : (0 : ℝ) ∈ Set.Icc (g7_4348_eval 3) (g7_4348_eval 4) := by rw [h3, h4]; norm_num
  obtain ⟨r₇, ⟨hr7_lo, _⟩, hr7⟩ :=
    intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4) hcont.continuousOn hI7
  have hr1_lt : r₁ < -2 := lt_of_le_of_ne hr1_hi (fun h => by rw [h, hm2] at hr1; norm_num at hr1)
  have hr2_gt : -2 < r₂ := lt_of_le_of_ne hr2_lo (fun h => by rw [← h, hm2] at hr2; norm_num at hr2)
  have hr2_lt : r₂ < -3 / 2 := lt_of_le_of_ne hr2_hi (fun h => by rw [h, hm3h] at hr2; norm_num at hr2)
  have hr3_gt : -3 / 2 < r₃ := lt_of_le_of_ne hr3_lo (fun h => by rw [← h, hm3h] at hr3; norm_num at hr3)
  have hr3_lt : r₃ < -5 / 4 := lt_of_le_of_ne hr3_hi (fun h => by rw [h, hm5q] at hr3; norm_num at hr3)
  have hr4_gt : -5 / 4 < r₄ := lt_of_le_of_ne hr4_lo (fun h => by rw [← h, hm5q] at hr4; norm_num at hr4)
  have hr4_lt : r₄ < -1 := lt_of_le_of_ne hr4_hi (fun h => by rw [h, hm1] at hr4; norm_num at hr4)
  have hr5_gt : -1 < r₅ := lt_of_le_of_ne hr5_lo (fun h => by rw [← h, hm1] at hr5; norm_num at hr5)
  have hr5_lt : r₅ < 1 := lt_of_le_of_ne hr5_hi (fun h => by rw [h, h1] at hr5; norm_num at hr5)
  have hr6_gt : 1 < r₆ := lt_of_le_of_ne hr6_lo (fun h => by rw [← h, h1] at hr6; norm_num at hr6)
  have hr6_lt : r₆ < 3 := lt_of_le_of_ne hr6_hi (fun h => by rw [h, h3] at hr6; norm_num at hr6)
  have hr7_gt : 3 < r₇ := lt_of_le_of_ne hr7_lo (fun h => by rw [← h, h3] at hr7; norm_num at hr7)
  exact ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇,
    hr1_lt.trans hr2_gt, hr2_lt.trans hr3_gt, hr3_lt.trans hr4_gt,
    hr4_lt.trans hr5_gt, hr5_lt.trans hr6_gt, hr6_lt.trans hr7_gt,
    hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩

/-! ### 5. $p = 5$-Only Witness (`4348 = 4 * 1087`, `4348 % 3 = 1`, `4348 % 7 = 1`, `4348 % 5 = 3`) -/

theorem g7_4348_p5_only_witness :
    (4348 : ℕ) = 4 * 1087 ∧
    4348 % 3 = 1 ∧
    4348 % 7 = 1 ∧
    4348 % 5 = 3 := by
  norm_num

end DarmonVonkH4348Septic

end Bsd389a1
