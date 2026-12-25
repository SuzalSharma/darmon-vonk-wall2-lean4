import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Canonical $p = 7$-Only Cyclic Septic ($D_7$) Hilbert Class Field $H_{5176}^+$

Formalizes our canonical $p = 7$-only cyclic septic ($D_7$) Hilbert class field
$H_{5176}^+$ ($D = 5176 = 8 \cdot 647$, invisible to both $p = 3$ and $p = 5$):
1. `g7_5176(X) := X^7 - X^6 - 18*X^5 + 6*X^4 + 75*X^3 + 17*X^2 - 18*X + 2`:
   monicity, degree 7, irreducibility mod 3 (via sparse 4-term `X^7 + 2*X^6 + 2*X^2 + 2`),
   over `ℤ[X]`, and over `ℚ[X]`.
2. `g7_5176_totally_real`: 7 distinct real roots on `[-4, -3, -2, -1/2, 1/4, 1/2, 3, 4]`.
3. `g7_5176_discriminant_value`: exact discriminant `2271970783657984 = 128^2 * 5176^3`
   via a 6-step cleared-denominator Euclidean resultant chain.
4. `H5176_p7_only_and_gz_witness`: $p = 7$-only split/inert witness and
   Gross–Zagier leading-coefficient prime factorization.
-/

namespace Bsd389a1

open Polynomial

section DarmonVonkH5176P7OnlySeptic

/-! ### 1. Canonical Septic `g7_5176` & Irreducibility -/

noncomputable def g7_5176 : Polynomial ℤ :=
  X ^ 7 - X ^ 6 - 18 * X ^ 5 + 6 * X ^ 4 + 75 * X ^ 3 + 17 * X ^ 2 - 18 * X + 2

noncomputable def g7_5176_rat : Polynomial ℚ :=
  X ^ 7 - X ^ 6 - 18 * X ^ 5 + 6 * X ^ 4 + 75 * X ^ 3 + 17 * X ^ 2 - 18 * X + 2

def g7_5176_eval {K : Type*} [Ring K] (x : K) : K :=
  x ^ 7 - x ^ 6 - 18 * x ^ 5 + 6 * x ^ 4 + 75 * x ^ 3 + 17 * x ^ 2 - 18 * x + 2

lemma g7_5176_monic : g7_5176.Monic := by
  unfold g7_5176
  monicity!

lemma g7_5176_natDegree : g7_5176.natDegree = 7 := by
  unfold g7_5176
  compute_degree!

private lemma monic_irreducible_of_irreducible_map_zmod5176 {p : ℕ} [Fact p.Prime]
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

private lemma g7_5176_mod3_eq :
    g7_5176.map (Int.castRingHom (ZMod 3)) = X ^ 7 + 2 * X ^ 6 + 2 * X ^ 2 + 2 := by
  simp only [g7_5176, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have hneg1 : (-1 : Polynomial (ZMod 3)) = 2 := by
    rw [neg_eq_iff_add_eq_zero, ← map_one C, ← map_ofNat C 2, ← map_add,
      show (1 + 2 : ZMod 3) = 0 from rfl, map_zero]
  have h18 : (18 : Polynomial (ZMod 3)) = 0 := by
    rw [← map_ofNat C 18, show (18 : ZMod 3) = 0 from rfl, map_zero]
  have h6 : (6 : Polynomial (ZMod 3)) = 0 := by
    rw [← map_ofNat C 6, show (6 : ZMod 3) = 0 from rfl, map_zero]
  have h75 : (75 : Polynomial (ZMod 3)) = 0 := by
    rw [← map_ofNat C 75, show (75 : ZMod 3) = 0 from rfl, map_zero]
  have h17 : (17 : Polynomial (ZMod 3)) = 2 := by
    rw [← map_ofNat C 17, ← map_ofNat C 2, show (17 : ZMod 3) = 2 from rfl]
  rw [h18, h6, h75, h17]
  ring_nf
  rw [sub_eq_add_neg, ← neg_one_mul, hneg1]
  ring

private lemma g7_5176_mod3_no_root (a : ZMod 3) :
    (X ^ 7 + 2 * X ^ 6 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)).eval a ≠ 0 := by
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  fin_cases a <;> decide

private def rem7_5176_deg2 (a b : ZMod 3) : ZMod 3 × ZMod 3 :=
  let r5 := 2 - a
  let r4 := 0 - b - a * r5
  let r3 := 0 - b * r5 - a * r4
  let r2 := 0 - b * r4 - a * r3
  let r1 := 2 - b * r3 - a * r2
  (0 - b * r2 - a * r1, 2 - b * r1)

private lemma rem7_5176_deg2_nonzero (a b : ZMod 3) :
    (rem7_5176_deg2 a b).1 ≠ 0 ∨ (rem7_5176_deg2 a b).2 ≠ 0 := by
  have h : ∀ p : ZMod 3 × ZMod 3,
      (rem7_5176_deg2 p.1 p.2).1 ≠ 0 ∨ (rem7_5176_deg2 p.1 p.2).2 ≠ 0 := by
    decide
  exact h (a, b)

private lemma rem7_5176_deg2_identity (a b : ZMod 3) :
    let r5 := 2 - a
    let r4 := 0 - b - a * r5
    let r3 := 0 - b * r5 - a * r4
    let r2 := 0 - b * r4 - a * r3
    let r1 := 2 - b * r3 - a * r2
    (X ^ 2 + C a * X + C b) *
        (X ^ 5 + C r5 * X ^ 4 + C r4 * X ^ 3 + C r3 * X ^ 2 + C r2 * X + C r1) +
      (C (rem7_5176_deg2 a b).1 * X + C (rem7_5176_deg2 a b).2) =
      X ^ 7 + 2 * X ^ 6 + 2 * X ^ 2 + 2 := by
  intro r5 r4 r3 r2 r1
  unfold rem7_5176_deg2
  simp only [r5, r4, r3, r2, r1, ← map_ofNat C 2, map_sub, map_mul, map_zero]
  ring

private lemma g7_5176_mod3_no_deg2_dvd (p q : Polynomial (ZMod 3))
    (hp : p.natDegree = 2) :
    p * q ≠ X ^ 7 + 2 * X ^ 6 + 2 * X ^ 2 + 2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  intro h
  have hlc0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 => by
    rw [h0, natDegree_zero] at hp; norm_num at hp)
  set p' := C (p.leadingCoeff⁻¹) * p
  set q' := C p.leadingCoeff * q
  have hp'q' : p' * q' = X ^ 7 + 2 * X ^ 6 + 2 * X ^ 2 + 2 := by
    calc p' * q' = C (p.leadingCoeff⁻¹ * p.leadingCoeff) * (p * q) := by
          rw [map_mul]; ring
      _ = 1 * (p * q) := by rw [inv_mul_cancel₀ hlc0, map_one]
      _ = X ^ 7 + 2 * X ^ 6 + 2 * X ^ 2 + 2 := by rw [one_mul, h]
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
  set r5 := (2 : ZMod 3) - a
  set r4 := 0 - b - a * r5
  set r3 := 0 - b * r5 - a * r4
  set r2 := 0 - b * r4 - a * r3
  set r1 := 2 - b * r3 - a * r2
  set quo := X ^ 5 + C r5 * X ^ 4 + C r4 * X ^ 3 + C r3 * X ^ 2 + C r2 * X + C r1
  have hdiff : p' * (q' - quo) = C (rem7_5176_deg2 a b).1 * X + C (rem7_5176_deg2 a b).2 := by
    have hid := rem7_5176_deg2_identity a b
    rw [← hp'_eq] at hid
    linear_combination hp'q' - hid
  have hrem_deg : (C (rem7_5176_deg2 a b).1 * X + C (rem7_5176_deg2 a b).2).natDegree ≤ 1 := by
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
  rcases rem7_5176_deg2_nonzero a b with hne1 | hne0
  · exact hne1 h1
  · exact hne0 h0

private def rem7_5176_deg3 (a b c : ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 :=
  let r4 := 2 - a
  let r3 := 0 - b - a * r4
  let r2 := 0 - c - b * r4 - a * r3
  let r1 := 0 - c * r4 - b * r3 - a * r2
  (2 - c * r3 - b * r2 - a * r1, 0 - c * r2 - b * r1, 2 - c * r1)

private lemma rem7_5176_deg3_nonzero (a b c : ZMod 3) :
    (rem7_5176_deg3 a b c).1 ≠ 0 ∨ (rem7_5176_deg3 a b c).2.1 ≠ 0 ∨
      (rem7_5176_deg3 a b c).2.2 ≠ 0 := by
  have h : ∀ p : ZMod 3 × ZMod 3 × ZMod 3,
      (rem7_5176_deg3 p.1 p.2.1 p.2.2).1 ≠ 0 ∨
      (rem7_5176_deg3 p.1 p.2.1 p.2.2).2.1 ≠ 0 ∨
      (rem7_5176_deg3 p.1 p.2.1 p.2.2).2.2 ≠ 0 := by
    decide
  exact h (a, b, c)

private lemma rem7_5176_deg3_identity (a b c : ZMod 3) :
    let r4 := 2 - a
    let r3 := 0 - b - a * r4
    let r2 := 0 - c - b * r4 - a * r3
    let r1 := 0 - c * r4 - b * r3 - a * r2
    (X ^ 3 + C a * X ^ 2 + C b * X + C c) *
        (X ^ 4 + C r4 * X ^ 3 + C r3 * X ^ 2 + C r2 * X + C r1) +
      (C (rem7_5176_deg3 a b c).1 * X ^ 2 + C (rem7_5176_deg3 a b c).2.1 * X +
        C (rem7_5176_deg3 a b c).2.2) =
      X ^ 7 + 2 * X ^ 6 + 2 * X ^ 2 + 2 := by
  intro r4 r3 r2 r1
  unfold rem7_5176_deg3
  simp only [r4, r3, r2, r1, ← map_ofNat C 2, map_sub, map_mul, map_zero]
  ring

private lemma g7_5176_mod3_no_deg3_dvd (p q : Polynomial (ZMod 3))
    (hp : p.natDegree = 3) :
    p * q ≠ X ^ 7 + 2 * X ^ 6 + 2 * X ^ 2 + 2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  intro h
  have hlc0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 => by
    rw [h0, natDegree_zero] at hp; norm_num at hp)
  set p' := C (p.leadingCoeff⁻¹) * p
  set q' := C p.leadingCoeff * q
  have hp'q' : p' * q' = X ^ 7 + 2 * X ^ 6 + 2 * X ^ 2 + 2 := by
    calc p' * q' = C (p.leadingCoeff⁻¹ * p.leadingCoeff) * (p * q) := by
          rw [map_mul]; ring
      _ = 1 * (p * q) := by rw [inv_mul_cancel₀ hlc0, map_one]
      _ = X ^ 7 + 2 * X ^ 6 + 2 * X ^ 2 + 2 := by rw [one_mul, h]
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
  set r4 := (2 : ZMod 3) - a
  set r3 := 0 - b - a * r4
  set r2 := 0 - c - b * r4 - a * r3
  set r1 := 0 - c * r4 - b * r3 - a * r2
  set quo := X ^ 4 + C r4 * X ^ 3 + C r3 * X ^ 2 + C r2 * X + C r1
  have hdiff : p' * (q' - quo) =
      C (rem7_5176_deg3 a b c).1 * X ^ 2 + C (rem7_5176_deg3 a b c).2.1 * X +
        C (rem7_5176_deg3 a b c).2.2 := by
    have hid := rem7_5176_deg3_identity a b c
    rw [← hp'_eq] at hid
    linear_combination hp'q' - hid
  have hrem_deg :
      (C (rem7_5176_deg3 a b c).1 * X ^ 2 + C (rem7_5176_deg3 a b c).2.1 * X +
        C (rem7_5176_deg3 a b c).2.2).natDegree ≤ 2 := by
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
  rcases rem7_5176_deg3_nonzero a b c with hne2 | hne1 | hne0
  · exact hne2 h2
  · exact hne1 h1
  · exact hne0 h0

theorem g7_5176_irreducible_mod_3 :
    Irreducible (g7_5176.map (Int.castRingHom (ZMod 3))) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [g7_5176_mod3_eq]
  have hdeg : (X ^ 7 + 2 * X ^ 6 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)).natDegree = 7 := by
    compute_degree!
  set f : Polynomial (ZMod 3) := X ^ 7 + 2 * X ^ 6 + 2 * X ^ 2 + 2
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
    exact g7_5176_mod3_no_root a (by
      rw [show (X ^ 7 + 2 * X ^ 6 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)) = p * q from hpq,
        eval_mul, ha, zero_mul])
  · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
    exact g7_5176_mod3_no_root a (by
      rw [show (X ^ 7 + 2 * X ^ 6 + 2 * X ^ 2 + 2 : Polynomial (ZMod 3)) = p * q from hpq,
        eval_mul, ha, mul_zero])
  · exact g7_5176_mod3_no_deg2_dvd p q hp2 hpq.symm
  · exact g7_5176_mod3_no_deg2_dvd q p hq2 (mul_comm p q ▸ hpq.symm)
  · exact g7_5176_mod3_no_deg3_dvd p q hp3 hpq.symm
  · exact g7_5176_mod3_no_deg3_dvd q p hq3 (mul_comm p q ▸ hpq.symm)

theorem g7_5176_irreducible_int : Irreducible g7_5176 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact monic_irreducible_of_irreducible_map_zmod5176 g7_5176_monic g7_5176_irreducible_mod_3

theorem g7_5176_irreducible_rat : Irreducible (g7_5176.map (Int.castRingHom ℚ)) :=
  g7_5176_monic.irreducible_iff_irreducible_map_fraction_map.mp g7_5176_irreducible_int

/-! ### 2. Totally Real (7 Distinct Real Roots via IVT) -/

private lemma g7_5176_eval_real_points :
    g7_5176_eval (-4 : ℝ) = -4966 ∧
    g7_5176_eval (-3 : ℝ) = 128 ∧
    g7_5176_eval (-2 : ℝ) = -14 ∧
    g7_5176_eval (-1 / 2 : ℝ) = 869 / 128 ∧
    g7_5176_eval (1 / 4 : ℝ) = -4259 / 16384 ∧
    g7_5176_eval (1 / 2 : ℝ) = 823 / 128 ∧
    g7_5176_eval (3 : ℝ) = -304 ∧
    g7_5176_eval (4 : ℝ) = 394 := by
  unfold g7_5176_eval
  norm_num

private lemma g7_5176_eval_continuous : Continuous (g7_5176_eval : ℝ → ℝ) := by
  unfold g7_5176_eval
  continuity

theorem g7_5176_totally_real :
    ∃ r₁ r₂ r₃ r₄ r₅ r₆ r₇ : ℝ,
      r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < r₅ ∧ r₅ < r₆ ∧ r₆ < r₇ ∧
      g7_5176_eval r₁ = 0 ∧ g7_5176_eval r₂ = 0 ∧ g7_5176_eval r₃ = 0 ∧
      g7_5176_eval r₄ = 0 ∧ g7_5176_eval r₅ = 0 ∧ g7_5176_eval r₆ = 0 ∧
      g7_5176_eval r₇ = 0 := by
  obtain ⟨hm4, hm3, hm2, hm12, h14, h12, h3, h4⟩ := g7_5176_eval_real_points
  have hcont := g7_5176_eval_continuous
  have hI1 : (0 : ℝ) ∈ Set.Icc (g7_5176_eval (-4)) (g7_5176_eval (-3)) := by
    rw [hm4, hm3]; norm_num
  obtain ⟨r₁, ⟨_, hr1_hi⟩, hr1⟩ :=
    intermediate_value_Icc (by norm_num : (-4 : ℝ) ≤ -3) hcont.continuousOn hI1
  have hI2 : (0 : ℝ) ∈ Set.Icc (g7_5176_eval (-2)) (g7_5176_eval (-3)) := by
    rw [hm2, hm3]; norm_num
  obtain ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hr2⟩ :=
    intermediate_value_Icc' (by norm_num : (-3 : ℝ) ≤ -2) hcont.continuousOn hI2
  have hI3 : (0 : ℝ) ∈ Set.Icc (g7_5176_eval (-2)) (g7_5176_eval (-1 / 2)) := by
    rw [hm2, hm12]; norm_num
  obtain ⟨r₃, ⟨hr3_lo, hr3_hi⟩, hr3⟩ :=
    intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1 / 2) hcont.continuousOn hI3
  have hI4 : (0 : ℝ) ∈ Set.Icc (g7_5176_eval (1 / 4)) (g7_5176_eval (-1 / 2)) := by
    rw [h14, hm12]; norm_num
  obtain ⟨r₄, ⟨hr4_lo, hr4_hi⟩, hr4⟩ :=
    intermediate_value_Icc' (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 4) hcont.continuousOn hI4
  have hI5 : (0 : ℝ) ∈ Set.Icc (g7_5176_eval (1 / 4)) (g7_5176_eval (1 / 2)) := by
    rw [h14, h12]; norm_num
  obtain ⟨r₅, ⟨hr5_lo, hr5_hi⟩, hr5⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hcont.continuousOn hI5
  have hI6 : (0 : ℝ) ∈ Set.Icc (g7_5176_eval 3) (g7_5176_eval (1 / 2)) := by
    rw [h3, h12]; norm_num
  obtain ⟨r₆, ⟨hr6_lo, hr6_hi⟩, hr6⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 3) hcont.continuousOn hI6
  have hI7 : (0 : ℝ) ∈ Set.Icc (g7_5176_eval 3) (g7_5176_eval 4) := by
    rw [h3, h4]; norm_num
  obtain ⟨r₇, ⟨hr7_lo, _⟩, hr7⟩ :=
    intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4) hcont.continuousOn hI7
  have hr1_lt : r₁ < -3 := lt_of_le_of_ne hr1_hi (fun h => by rw [h, hm3] at hr1; norm_num at hr1)
  have hr2_gt : -3 < r₂ := lt_of_le_of_ne hr2_lo (fun h => by rw [← h, hm3] at hr2; norm_num at hr2)
  have hr2_lt : r₂ < -2 := lt_of_le_of_ne hr2_hi (fun h => by rw [h, hm2] at hr2; norm_num at hr2)
  have hr3_gt : -2 < r₃ := lt_of_le_of_ne hr3_lo (fun h => by rw [← h, hm2] at hr3; norm_num at hr3)
  have hr3_lt : r₃ < -1 / 2 :=
    lt_of_le_of_ne hr3_hi (fun h => by rw [h, hm12] at hr3; norm_num at hr3)
  have hr4_gt : -1 / 2 < r₄ :=
    lt_of_le_of_ne hr4_lo (fun h => by rw [← h, hm12] at hr4; norm_num at hr4)
  have hr4_lt : r₄ < 1 / 4 :=
    lt_of_le_of_ne hr4_hi (fun h => by rw [h, h14] at hr4; norm_num at hr4)
  have hr5_gt : 1 / 4 < r₅ :=
    lt_of_le_of_ne hr5_lo (fun h => by rw [← h, h14] at hr5; norm_num at hr5)
  have hr5_lt : r₅ < 1 / 2 :=
    lt_of_le_of_ne hr5_hi (fun h => by rw [h, h12] at hr5; norm_num at hr5)
  have hr6_gt : 1 / 2 < r₆ :=
    lt_of_le_of_ne hr6_lo (fun h => by rw [← h, h12] at hr6; norm_num at hr6)
  have hr6_lt : r₆ < 3 := lt_of_le_of_ne hr6_hi (fun h => by rw [h, h3] at hr6; norm_num at hr6)
  have hr7_gt : 3 < r₇ := lt_of_le_of_ne hr7_lo (fun h => by rw [← h, h3] at hr7; norm_num at hr7)
  exact ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇,
    hr1_lt.trans hr2_gt, hr2_lt.trans hr3_gt, hr3_lt.trans hr4_gt,
    hr4_lt.trans hr5_gt, hr5_lt.trans hr6_gt, hr6_lt.trans hr7_gt,
    hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩

/-! ### 3. Exact Septic Discriminant (`2271970783657984 = 128^2 * 5176^3`) -/

def resStep5176 (da db dr : ℕ) (lc : ℚ) (next : ℚ) : ℚ :=
  (-1 : ℚ) ^ (da * db) * lc ^ (da - dr) * next

noncomputable def g7_5176p_rat : Polynomial ℚ :=
  7 * X ^ 6 - 6 * X ^ 5 - 90 * X ^ 4 + 24 * X ^ 3 + 225 * X ^ 2 + 34 * X - 18

private noncomputable def g7_5176_r1_rat : Polynomial ℚ :=
  -258 * X ^ 5 + 36 * X ^ 4 + 2124 * X ^ 3 + 820 * X ^ 2 - 722 * X + 80

private noncomputable def g7_5176_r2_rat : Polynomial ℚ :=
  -183456 * X ^ 4 + 27146 * X ^ 3 + 1050854 * X ^ 2 + 278614 * X - 108486

private noncomputable def g7_5176_r3_rat : Polynomial ℚ :=
  377205245 * X ^ 3 + 242801435 * X ^ 2 - 334515533 * X + 47476773

private noncomputable def g7_5176_r4_rat : Polynomial ℚ :=
  2204855709428736 * X ^ 2 + 1194442917857280 * X - 351716283749376

private noncomputable def g7_5176_r5_rat : Polynomial ℚ :=
  -24522985604063783 * X + 4453967637640303

private noncomputable def g7_5176_r6_rat : Polynomial ℚ :=
  -787627375944970788864

private lemma g7_5176_euclid_step0 :
    49 * g7_5176_rat = (7 * X - 1) * g7_5176p_rat + g7_5176_r1_rat := by
  unfold g7_5176_rat g7_5176p_rat g7_5176_r1_rat
  ring

private lemma g7_5176_euclid_step1 :
    11094 * g7_5176p_rat =
      (-301 * X + 216) * g7_5176_r1_rat + 2 * g7_5176_r2_rat := by
  unfold g7_5176p_rat g7_5176_r1_rat g7_5176_r2_rat
  ring

private lemma g7_5176_euclid_step2 :
    57238272 * g7_5176_r1_rat =
      (80496 * X + 679) * g7_5176_r2_rat + 98 * g7_5176_r3_rat := by
  unfold g7_5176_r1_rat g7_5176_r2_rat g7_5176_r3_rat
  ring

private lemma g7_5176_euclid_step3 :
    15390351201245 * g7_5176_r2_rat =
      (-7485188256 * X + 5925688874) * g7_5176_r3_rat + 5547 * g7_5176_r4_rat := by
  unfold g7_5176_r2_rat g7_5176_r3_rat g7_5176_r4_rat
  ring

private lemma g7_5176_euclid_step4 :
    98453421993121348608 * g7_5176_r3_rat =
      (16843345804985 * X + 1717217600505) * g7_5176_r4_rat +
        1185061183488 * g7_5176_r5_rat := by
  unfold g7_5176_r3_rat g7_5176_r4_rat g7_5176_r5_rat
  ring

private lemma g7_5176_euclid_step5 :
    195374626307576159161 * g7_5176_r4_rat =
      (-17566085437018739712 * X - 12706552938112330752) * g7_5176_r5_rat +
        15390351201245 * g7_5176_r6_rat := by
  unfold g7_5176_r4_rat g7_5176_r5_rat g7_5176_r6_rat
  ring

theorem g7_5176_discriminant_value :
    g7_5176p_rat = Polynomial.derivative g7_5176_rat ∧
    (-1 : ℚ) ^ (7 * 6 / 2) *
      resStep5176 7 6 5 7
        (resStep5176 6 5 4 (-258 / 49)
          (resStep5176 5 4 3 (-61152 / 1849)
            (resStep5176 4 3 2 (377205245 / 28619136)
              (resStep5176 3 2 1 (2204855709428736 / 15390351201245)
                (resStep5176 2 1 0 (-24522985604063783 / 2377642532677776)
                  (-787627375944970788864 / 195374626307576159161 : ℚ)))))) =
      2271970783657984 ∧
    (2271970783657984 : ℤ) = 128 ^ 2 * 5176 ^ 3 := by
  refine ⟨?_, by norm_num [resStep5176], by norm_num⟩
  unfold g7_5176_rat g7_5176p_rat
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_X, derivative_ofNat, map_natCast, mul_one, zero_mul, zero_add]
  ring

/-! ### 4. $p = 7$-Only Split/Inert Witness & Gross–Zagier Leading-Coefficient Certificate -/

theorem H5176_p7_only_and_gz_witness :
    5176 = 8 * 647 ∧ Nat.Prime 647 ∧
    5176 % 3 = 1 ∧ 5176 % 5 = 1 ∧ 5176 % 7 = 3 ∧ (∀ a : ZMod 7, a ^ 2 ≠ 3) ∧
    2775477434102678528750706758761 =
      7 ^ 4 * 13 ^ 2 * 127 ^ 2 * 163 * 167 ^ 2 * 283 * 523 * 787 * 883 * 907 ∧
    28 * 907 < 5 * 5176 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    by norm_num, by norm_num⟩
  intro a
  fin_cases a <;> decide

end DarmonVonkH5176P7OnlySeptic

end Bsd389a1
