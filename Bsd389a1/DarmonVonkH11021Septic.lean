import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Canonical Septic Generator for $H_{11021}^+$ ($D_7$ Cyclic Septic)

Formalizes the canonical septic generator of the cyclic septic real-quadratic Hilbert class
field $H_{11021}^+$ ($D_2 = 11021 = 103 \cdot 107$, $h^+ = 14$, Galois group $D_7$):
  `g7(X) := X^7 + 3*X^6 - 30*X^5 - 66*X^4 + 256*X^3 + 370*X^2 - 539*X - 331`

Proves:
1. `g7_monic`, `g7_natDegree` (`natDegree = 7`)
2. `g7_irreducible_mod_5`, `g7_irreducible_int`, `g7_irreducible_rat`
3. `g7_discriminant` (`23699104381929664106496 = 133056^2 * 11021^3`,
   `133056 = 2^6 * 3^3 * 7 * 11`, `11021 = 103 * 107`)
4. `g7_totally_real` (7 distinct real roots via `intermediate_value_Icc` on `[-6, -4, -3, -1, 0, 2, 7/2, 4]`)
5. `dedekind_mod2_obstruction_D7` (`11021 % 8 = 5`, uniqueness of `X^2 + X + 1` in `(ZMod 2)[X]`,
   blocking 3 distinct degree-2 primes in `(1, 2, 2, 2)`)
-/

namespace Bsd389a1

open Polynomial

section DarmonVonkH11021Septic

noncomputable def g7_int : Polynomial ℤ :=
  X ^ 7 + 3 * X ^ 6 - 30 * X ^ 5 - 66 * X ^ 4 + 256 * X ^ 3 + 370 * X ^ 2 - 539 * X - 331

noncomputable def g7_rat : Polynomial ℚ :=
  X ^ 7 + 3 * X ^ 6 - 30 * X ^ 5 - 66 * X ^ 4 + 256 * X ^ 3 + 370 * X ^ 2 - 539 * X - 331

def g7_eval {K : Type*} [Ring K] (x : K) : K :=
  x ^ 7 + 3 * x ^ 6 - 30 * x ^ 5 - 66 * x ^ 4 + 256 * x ^ 3 + 370 * x ^ 2 - 539 * x - 331

lemma g7_rat_eq_map : g7_rat = g7_int.map (Int.castRingHom ℚ) := by
  simp [g7_rat, g7_int, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]

/-! ### 1. Monicity and Degree -/

lemma g7_natDegree : g7_int.natDegree = 7 := by
  unfold g7_int
  compute_degree!

lemma g7_monic : g7_int.Monic := by
  unfold g7_int
  monicity!

lemma g7_rat_natDegree : g7_rat.natDegree = 7 := by
  unfold g7_rat
  compute_degree!

lemma g7_rat_monic : g7_rat.Monic := by
  unfold g7_rat
  monicity!

/-! ### 2. Irreducibility mod 5, over ℤ, and over ℚ -/

private lemma monic_irreducible_of_irreducible_map_zmod7 {p : ℕ} [Fact p.Prime]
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

private lemma g7_mod5_eq :
    g7_int.map (Int.castRingHom (ZMod 5)) =
      X ^ 7 + 3 * X ^ 6 + 4 * X ^ 4 + X ^ 3 + X + 4 := by
  simp only [g7_int, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have h30 : (30 : Polynomial (ZMod 5)) = 0 := by
    rw [← map_ofNat C 30, show (30 : ZMod 5) = 0 from rfl, map_zero]
  have h66 : (-66 : Polynomial (ZMod 5)) = 4 := by
    rw [← map_ofNat C 66, ← map_neg C, ← map_ofNat C 4]; congr 1
  have h256 : (256 : Polynomial (ZMod 5)) = 1 := by
    rw [← map_ofNat C 256, show (256 : ZMod 5) = 1 from rfl, map_one]
  have h370 : (370 : Polynomial (ZMod 5)) = 0 := by
    rw [← map_ofNat C 370, show (370 : ZMod 5) = 0 from rfl, map_zero]
  have h539 : (-539 : Polynomial (ZMod 5)) = 1 := by
    rw [← map_ofNat C 539, ← map_neg C, ← map_one C]; congr 1
  have h331 : (-331 : Polynomial (ZMod 5)) = 4 := by
    rw [← map_ofNat C 331, ← map_neg C, ← map_ofNat C 4]; congr 1
  rw [h30, zero_mul, sub_zero]
  rw [sub_eq_add_neg _ (66 * X ^ 4), neg_mul_eq_neg_mul, h66]
  rw [h256, one_mul, h370, zero_mul, add_zero]
  rw [sub_eq_add_neg _ (539 * X), neg_mul_eq_neg_mul, h539, one_mul]
  rw [sub_eq_add_neg _ (331 : Polynomial (ZMod 5)), h331]

private lemma g7_mod5_no_root (a : ZMod 5) :
    (X ^ 7 + 3 * X ^ 6 + 4 * X ^ 4 + X ^ 3 + X + 4 : Polynomial (ZMod 5)).eval a ≠ 0 := by
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  fin_cases a <;> decide

private def rem7_deg2 (a b : ZMod 5) : ZMod 5 × ZMod 5 :=
  let r5 := 3 - a
  let r4 := 0 - b - a * r5
  let r3 := 4 - b * r5 - a * r4
  let r2 := 1 - b * r4 - a * r3
  let r1 := 0 - b * r3 - a * r2
  (1 - b * r2 - a * r1, 4 - b * r1)

private lemma rem7_deg2_nonzero (a b : ZMod 5) :
    (rem7_deg2 a b).1 ≠ 0 ∨ (rem7_deg2 a b).2 ≠ 0 := by
  have h : ∀ p : ZMod 5 × ZMod 5, (rem7_deg2 p.1 p.2).1 ≠ 0 ∨ (rem7_deg2 p.1 p.2).2 ≠ 0 := by
    decide
  exact h (a, b)

private lemma rem7_deg2_identity (a b : ZMod 5) :
    let r5 := 3 - a
    let r4 := 0 - b - a * r5
    let r3 := 4 - b * r5 - a * r4
    let r2 := 1 - b * r4 - a * r3
    let r1 := 0 - b * r3 - a * r2
    (X ^ 2 + C a * X + C b) *
        (X ^ 5 + C r5 * X ^ 4 + C r4 * X ^ 3 + C r3 * X ^ 2 + C r2 * X + C r1) +
      (C (rem7_deg2 a b).1 * X + C (rem7_deg2 a b).2) =
      X ^ 7 + 3 * X ^ 6 + 4 * X ^ 4 + X ^ 3 + X + 4 := by
  intro r5 r4 r3 r2 r1
  unfold rem7_deg2
  simp only [r5, r4, r3, r2, r1, ← map_ofNat C 3, ← map_ofNat C 4,
    map_sub, map_add, map_mul, map_one, map_zero]
  ring

private lemma g7_mod5_no_deg2_dvd (p q : Polynomial (ZMod 5))
    (hp : p.natDegree = 2) :
    p * q ≠ X ^ 7 + 3 * X ^ 6 + 4 * X ^ 4 + X ^ 3 + X + 4 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro h
  have hlc0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 => by
    rw [h0, natDegree_zero] at hp; norm_num at hp)
  set p' := C (p.leadingCoeff⁻¹) * p
  set q' := C p.leadingCoeff * q
  have hp'q' : p' * q' = X ^ 7 + 3 * X ^ 6 + 4 * X ^ 4 + X ^ 3 + X + 4 := by
    calc p' * q' = C (p.leadingCoeff⁻¹ * p.leadingCoeff) * (p * q) := by
          rw [map_mul]; ring
      _ = 1 * (p * q) := by rw [inv_mul_cancel₀ hlc0, map_one]
      _ = X ^ 7 + 3 * X ^ 6 + 4 * X ^ 4 + X ^ 3 + X + 4 := by rw [one_mul, h]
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
  set r5 := (3 : ZMod 5) - a
  set r4 := 0 - b - a * r5
  set r3 := 4 - b * r5 - a * r4
  set r2 := 1 - b * r4 - a * r3
  set r1 := 0 - b * r3 - a * r2
  set quo := X ^ 5 + C r5 * X ^ 4 + C r4 * X ^ 3 + C r3 * X ^ 2 + C r2 * X + C r1
  have hdiff : p' * (q' - quo) = C (rem7_deg2 a b).1 * X + C (rem7_deg2 a b).2 := by
    have hid := rem7_deg2_identity a b
    rw [← hp'_eq] at hid
    linear_combination hp'q' - hid
  have hrem_deg : (C (rem7_deg2 a b).1 * X + C (rem7_deg2 a b).2).natDegree ≤ 1 := by
    compute_degree!
  have hq0 : q' - quo = 0 := by
    by_contra hne
    have hmul_deg : (p' * (q' - quo)).natDegree = p'.natDegree + (q' - quo).natDegree :=
      natDegree_mul hp'_monic.ne_zero hne
    rw [hdiff, hp'_deg] at hmul_deg
    omega
  rw [hq0, mul_zero] at hdiff
  have h1 := congrArg (fun t : Polynomial (ZMod 5) => t.coeff 1) hdiff.symm
  have h0 := congrArg (fun t : Polynomial (ZMod 5) => t.coeff 0) hdiff.symm
  simp only [coeff_zero, coeff_add, coeff_C_mul, coeff_X, coeff_C, ite_true, ite_false,
    one_ne_zero, mul_one, mul_zero, add_zero, zero_add] at h1 h0
  rcases rem7_deg2_nonzero a b with hne1 | hne0
  · exact hne1 h1
  · exact hne0 h0

private def rem7_deg3 (a b c : ZMod 5) : ZMod 5 × ZMod 5 × ZMod 5 :=
  let r4 := 3 - a
  let r3 := 0 - b - a * r4
  let r2 := 4 - c - b * r4 - a * r3
  let r1 := 1 - c * r4 - b * r3 - a * r2
  (0 - c * r3 - b * r2 - a * r1, 1 - c * r2 - b * r1, 4 - c * r1)

private lemma rem7_deg3_nonzero (a b c : ZMod 5) :
    (rem7_deg3 a b c).1 ≠ 0 ∨ (rem7_deg3 a b c).2.1 ≠ 0 ∨ (rem7_deg3 a b c).2.2 ≠ 0 := by
  fin_cases a
  · exact (by decide : ∀ p : ZMod 5 × ZMod 5,
      (rem7_deg3 0 p.1 p.2).1 ≠ 0 ∨ (rem7_deg3 0 p.1 p.2).2.1 ≠ 0 ∨ (rem7_deg3 0 p.1 p.2).2.2 ≠ 0) (b, c)
  · exact (by decide : ∀ p : ZMod 5 × ZMod 5,
      (rem7_deg3 1 p.1 p.2).1 ≠ 0 ∨ (rem7_deg3 1 p.1 p.2).2.1 ≠ 0 ∨ (rem7_deg3 1 p.1 p.2).2.2 ≠ 0) (b, c)
  · exact (by decide : ∀ p : ZMod 5 × ZMod 5,
      (rem7_deg3 2 p.1 p.2).1 ≠ 0 ∨ (rem7_deg3 2 p.1 p.2).2.1 ≠ 0 ∨ (rem7_deg3 2 p.1 p.2).2.2 ≠ 0) (b, c)
  · exact (by decide : ∀ p : ZMod 5 × ZMod 5,
      (rem7_deg3 3 p.1 p.2).1 ≠ 0 ∨ (rem7_deg3 3 p.1 p.2).2.1 ≠ 0 ∨ (rem7_deg3 3 p.1 p.2).2.2 ≠ 0) (b, c)
  · exact (by decide : ∀ p : ZMod 5 × ZMod 5,
      (rem7_deg3 4 p.1 p.2).1 ≠ 0 ∨ (rem7_deg3 4 p.1 p.2).2.1 ≠ 0 ∨ (rem7_deg3 4 p.1 p.2).2.2 ≠ 0) (b, c)

private lemma rem7_deg3_identity (a b c : ZMod 5) :
    let r4 := 3 - a
    let r3 := 0 - b - a * r4
    let r2 := 4 - c - b * r4 - a * r3
    let r1 := 1 - c * r4 - b * r3 - a * r2
    (X ^ 3 + C a * X ^ 2 + C b * X + C c) *
        (X ^ 4 + C r4 * X ^ 3 + C r3 * X ^ 2 + C r2 * X + C r1) +
      (C (rem7_deg3 a b c).1 * X ^ 2 + C (rem7_deg3 a b c).2.1 * X +
        C (rem7_deg3 a b c).2.2) =
      X ^ 7 + 3 * X ^ 6 + 4 * X ^ 4 + X ^ 3 + X + 4 := by
  intro r4 r3 r2 r1
  unfold rem7_deg3
  simp only [r4, r3, r2, r1, ← map_ofNat C 3, ← map_ofNat C 4,
    map_sub, map_add, map_mul, map_one, map_zero]
  ring

private lemma g7_mod5_no_deg3_dvd (p q : Polynomial (ZMod 5))
    (hp : p.natDegree = 3) :
    p * q ≠ X ^ 7 + 3 * X ^ 6 + 4 * X ^ 4 + X ^ 3 + X + 4 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro h
  have hlc0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 => by
    rw [h0, natDegree_zero] at hp; norm_num at hp)
  set p' := C (p.leadingCoeff⁻¹) * p
  set q' := C p.leadingCoeff * q
  have hp'q' : p' * q' = X ^ 7 + 3 * X ^ 6 + 4 * X ^ 4 + X ^ 3 + X + 4 := by
    calc p' * q' = C (p.leadingCoeff⁻¹ * p.leadingCoeff) * (p * q) := by
          rw [map_mul]; ring
      _ = 1 * (p * q) := by rw [inv_mul_cancel₀ hlc0, map_one]
      _ = X ^ 7 + 3 * X ^ 6 + 4 * X ^ 4 + X ^ 3 + X + 4 := by rw [one_mul, h]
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
  set r4 := (3 : ZMod 5) - a
  set r3 := 0 - b - a * r4
  set r2 := 4 - c - b * r4 - a * r3
  set r1 := 1 - c * r4 - b * r3 - a * r2
  set quo := X ^ 4 + C r4 * X ^ 3 + C r3 * X ^ 2 + C r2 * X + C r1
  have hdiff : p' * (q' - quo) =
      C (rem7_deg3 a b c).1 * X ^ 2 + C (rem7_deg3 a b c).2.1 * X +
        C (rem7_deg3 a b c).2.2 := by
    have hid := rem7_deg3_identity a b c
    rw [← hp'_eq] at hid
    linear_combination hp'q' - hid
  have hrem_deg :
      (C (rem7_deg3 a b c).1 * X ^ 2 + C (rem7_deg3 a b c).2.1 * X +
        C (rem7_deg3 a b c).2.2).natDegree ≤ 2 := by
    compute_degree!
  have hq0 : q' - quo = 0 := by
    by_contra hne
    have hmul_deg : (p' * (q' - quo)).natDegree = p'.natDegree + (q' - quo).natDegree :=
      natDegree_mul hp'_monic.ne_zero hne
    rw [hdiff, hp'_deg] at hmul_deg
    omega
  rw [hq0, mul_zero] at hdiff
  have h2 := congrArg (fun t : Polynomial (ZMod 5) => t.coeff 2) hdiff.symm
  have h1 := congrArg (fun t : Polynomial (ZMod 5) => t.coeff 1) hdiff.symm
  have h0 := congrArg (fun t : Polynomial (ZMod 5) => t.coeff 0) hdiff.symm
  simp only [coeff_zero, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
    ite_true, ite_false, one_ne_zero, mul_one, mul_zero, add_zero] at h2 h1 h0
  norm_num at h2 h1 h0
  rcases rem7_deg3_nonzero a b c with hne2 | hne1 | hne0
  · exact hne2 h2
  · exact hne1 h1
  · exact hne0 h0

theorem g7_irreducible_mod_5 :
    Irreducible (g7_int.map (Int.castRingHom (ZMod 5))) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [g7_mod5_eq]
  set f : Polynomial (ZMod 5) := X ^ 7 + 3 * X ^ 6 + 4 * X ^ 4 + X ^ 3 + X + 4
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
    exact g7_mod5_no_root a (by rw [show (X ^ 7 + 3 * X ^ 6 + 4 * X ^ 4 + X ^ 3 + X + 4 : Polynomial (ZMod 5)) = p * q from hpq, eval_mul, ha, zero_mul])
  · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
    exact g7_mod5_no_root a (by rw [show (X ^ 7 + 3 * X ^ 6 + 4 * X ^ 4 + X ^ 3 + X + 4 : Polynomial (ZMod 5)) = p * q from hpq, eval_mul, ha, mul_zero])
  · exact g7_mod5_no_deg2_dvd p q hp2 hpq.symm
  · exact g7_mod5_no_deg2_dvd q p hq2 (mul_comm p q ▸ hpq.symm)
  · exact g7_mod5_no_deg3_dvd p q hp3 hpq.symm
  · exact g7_mod5_no_deg3_dvd q p hq3 (mul_comm p q ▸ hpq.symm)

theorem g7_irreducible_int : Irreducible g7_int := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact monic_irreducible_of_irreducible_map_zmod7 g7_monic g7_irreducible_mod_5

theorem g7_irreducible_rat : Irreducible g7_rat := by
  rw [g7_rat_eq_map]
  exact g7_monic.irreducible_iff_irreducible_map_fraction_map.mp g7_irreducible_int

/-! ### 3. Exact Septic Discriminant (`23699104381929664106496 = 133056^2 * 11021^3`) -/

def resStep7 (da db dr : ℕ) (lc : ℚ) (next : ℚ) : ℚ :=
  (-1 : ℚ) ^ (da * db) * lc ^ (da - dr) * next

noncomputable def g7p_int : Polynomial ℤ :=
  7 * X ^ 6 + 18 * X ^ 5 - 150 * X ^ 4 - 264 * X ^ 3 + 768 * X ^ 2 + 740 * X - 539

noncomputable def g7p_rat : Polynomial ℚ :=
  7 * X ^ 6 + 18 * X ^ 5 - 150 * X ^ 4 - 264 * X ^ 3 + 768 * X ^ 2 + 740 * X - 539

private noncomputable def g7_r1_int : Polynomial ℤ :=
  -474 * X ^ 5 - 936 * X ^ 4 + 7960 * X ^ 3 + 10646 * X ^ 2 - 24858 * X - 14602

private noncomputable def g7_r2_int : Polynomial ℤ :=
  -761950 * X ^ 4 - 685853 * X ^ 3 + 9262617 * X ^ 2 + 5715997 * X - 12501027

private noncomputable def g7_r3_int : Polynomial ℤ :=
  321150857117 * X ^ 3 + 108615911287 * X ^ 2 - 2527104552933 * X - 755084653847

private noncomputable def g7_r4_int : Polynomial ℤ :=
  3011348599322849257500 * X ^ 2 + 490225579525593135000 * X - 11922570639118245802500

private noncomputable def g7_r5_int : Polynomial ℤ :=
  -4152055447290107216770334 * X - 1746617817692983895228010

private lemma g7_euclid_step1 :
    49 * g7_int = (7 * X + 3) * g7p_int + g7_r1_int := by
  unfold g7_int g7p_int g7_r1_int
  ring

private lemma g7_euclid_step2 :
    1834854 * g7p_int = (-27097 * X - 16170) * g7_r1_int + 98 * g7_r2_int := by
  unfold g7p_int g7_r1_int g7_r2_int
  ring

private lemma g7_euclid_step3 :
    110918071083750 * g7_r1_int =
      (69000808050 * X + 74145158253) * g7_r2_int + 917427 * g7_r3_int := by
  unfold g7_r1_int g7_r2_int g7_r3_int
  ring

private lemma g7_euclid_step4 :
    97901841178317150051886051250 * g7_r2_int =
      (-232278090600400346687500 * X - 130521759684528800148750) * g7_r3_int +
        110918071083750 * g7_r4_int := by
  unfold g7_r2_int g7_r3_int g7_r4_int
  ring

private lemma g7_euclid_step5 :
    127516292142992183646927710699512632723344452500 * g7_r3_int =
      (13599211505208141186778754414736028359 * X +
          2385514893703768664276414261623124687) * g7_r4_int +
        38843142898544399185986102149745000 * g7_r5_int := by
  unfold g7_r3_int g7_r4_int g7_r5_int
  ring

private lemma g7_euclid_step6 :
    5072014588327528933398615695860327430429645040650625 * g7_r4_int =
      (-3678564561625418010442446473515276566085132031250 * X +
          948594055629579368979799287791506506803744531250) * g7_r5_int +
        321397262153545714864873400022967851080625 *
          (-182996645766554754714164625810000 : Polynomial ℤ) := by
  unfold g7_r4_int g7_r5_int
  ring

theorem g7_discriminant :
    g7p_rat = Polynomial.derivative g7_rat ∧
    (-1 : ℚ) ^ (7 * 6 / 2) *
      resStep7 7 6 5 7
        (resStep7 6 5 4 (-474 / 49)
          (resStep7 5 4 3 (-761950 / 18723)
            (resStep7 4 3 2 (321150857117 / 5924161250)
              (resStep7 3 2 1 (3011348599322849257500 / 16525856918279722729)
                (resStep7 2 1 0 (-4152055447290107216770334 / 19448145033740369375625)
                  ((-182996645766554754714164625810000 / 260796830727462569446169834041 : ℚ) ^ 1)))))) =
      23699104381929664106496 ∧
    (23699104381929664106496 : ℤ) = 133056 ^ 2 * 11021 ^ 3 ∧
    (133056 : ℤ) = 2 ^ 6 * 3 ^ 3 * 7 * 11 ∧
    (11021 : ℤ) = 103 * 107 ∧
    Nat.Prime 103 ∧ Nat.Prime 107 := by
  refine ⟨?_, by norm_num [resStep7], by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  unfold g7_rat g7p_rat
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_X, derivative_ofNat, map_natCast, mul_one, zero_mul, zero_add, sub_zero]
  ring

/-! ### 4. Totally Real (7 Distinct Real Roots via IVT) -/

private lemma g7_eval_real_points :
    g7_eval (-6 : ℝ) = -31297 ∧
    g7_eval (-4 : ℝ) = 1089 ∧
    g7_eval (-3 : ℝ) = -352 ∧
    g7_eval (-1 : ℝ) = 288 ∧
    g7_eval (0 : ℝ) = -331 ∧
    g7_eval (2 : ℝ) = 423 ∧
    g7_eval (7 / 2 : ℝ) = -53883 / 128 ∧
    g7_eval (4 : ℝ) = 873 := by
  unfold g7_eval
  norm_num

private lemma g7_eval_continuous : Continuous (g7_eval : ℝ → ℝ) := by
  unfold g7_eval
  continuity

theorem g7_totally_real :
    ∃ r₁ r₂ r₃ r₄ r₅ r₆ r₇ : ℝ,
      r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < r₅ ∧ r₅ < r₆ ∧ r₆ < r₇ ∧
      g7_eval r₁ = 0 ∧ g7_eval r₂ = 0 ∧ g7_eval r₃ = 0 ∧ g7_eval r₄ = 0 ∧
      g7_eval r₅ = 0 ∧ g7_eval r₆ = 0 ∧ g7_eval r₇ = 0 := by
  obtain ⟨hm6, hm4, hm3, hm1, h0, h2, h7h, h4⟩ := g7_eval_real_points
  have hcont := g7_eval_continuous
  have hI1 : (0 : ℝ) ∈ Set.Icc (g7_eval (-6)) (g7_eval (-4)) := by rw [hm6, hm4]; norm_num
  obtain ⟨r₁, ⟨_, hr1_hi⟩, hr1⟩ :=
    intermediate_value_Icc (by norm_num : (-6 : ℝ) ≤ -4) hcont.continuousOn hI1
  have hI2 : (0 : ℝ) ∈ Set.Icc (g7_eval (-3)) (g7_eval (-4)) := by rw [hm3, hm4]; norm_num
  obtain ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hr2⟩ :=
    intermediate_value_Icc' (by norm_num : (-4 : ℝ) ≤ -3) hcont.continuousOn hI2
  have hI3 : (0 : ℝ) ∈ Set.Icc (g7_eval (-3)) (g7_eval (-1)) := by rw [hm3, hm1]; norm_num
  obtain ⟨r₃, ⟨hr3_lo, hr3_hi⟩, hr3⟩ :=
    intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ -1) hcont.continuousOn hI3
  have hI4 : (0 : ℝ) ∈ Set.Icc (g7_eval 0) (g7_eval (-1)) := by rw [h0, hm1]; norm_num
  obtain ⟨r₄, ⟨hr4_lo, hr4_hi⟩, hr4⟩ :=
    intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) hcont.continuousOn hI4
  have hI5 : (0 : ℝ) ∈ Set.Icc (g7_eval 0) (g7_eval 2) := by rw [h0, h2]; norm_num
  obtain ⟨r₅, ⟨hr5_lo, hr5_hi⟩, hr5⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hcont.continuousOn hI5
  have hI6 : (0 : ℝ) ∈ Set.Icc (g7_eval (7 / 2)) (g7_eval 2) := by rw [h7h, h2]; norm_num
  obtain ⟨r₆, ⟨hr6_lo, hr6_hi⟩, hr6⟩ :=
    intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 7 / 2) hcont.continuousOn hI6
  have hI7 : (0 : ℝ) ∈ Set.Icc (g7_eval (7 / 2)) (g7_eval 4) := by rw [h7h, h4]; norm_num
  obtain ⟨r₇, ⟨hr7_lo, _⟩, hr₇⟩ :=
    intermediate_value_Icc (by norm_num : (7 / 2 : ℝ) ≤ 4) hcont.continuousOn hI7
  have hr1_lt : r₁ < -4 := lt_of_le_of_ne hr1_hi (fun h => by rw [h, hm4] at hr1; norm_num at hr1)
  have hr2_gt : -4 < r₂ := lt_of_le_of_ne hr2_lo (fun h => by rw [← h, hm4] at hr2; norm_num at hr2)
  have hr2_lt : r₂ < -3 := lt_of_le_of_ne hr2_hi (fun h => by rw [h, hm3] at hr2; norm_num at hr2)
  have hr3_gt : -3 < r₃ := lt_of_le_of_ne hr3_lo (fun h => by rw [← h, hm3] at hr3; norm_num at hr3)
  have hr3_lt : r₃ < -1 := lt_of_le_of_ne hr3_hi (fun h => by rw [h, hm1] at hr3; norm_num at hr3)
  have hr4_gt : -1 < r₄ := lt_of_le_of_ne hr4_lo (fun h => by rw [← h, hm1] at hr4; norm_num at hr4)
  have hr4_lt : r₄ < 0 := lt_of_le_of_ne hr4_hi (fun h => by rw [h, h0] at hr4; norm_num at hr4)
  have hr5_gt : 0 < r₅ := lt_of_le_of_ne hr5_lo (fun h => by rw [← h, h0] at hr5; norm_num at hr5)
  have hr5_lt : r₅ < 2 := lt_of_le_of_ne hr5_hi (fun h => by rw [h, h2] at hr5; norm_num at hr5)
  have hr6_gt : 2 < r₆ := lt_of_le_of_ne hr6_lo (fun h => by rw [← h, h2] at hr6; norm_num at hr6)
  have hr6_lt : r₆ < 7 / 2 := lt_of_le_of_ne hr6_hi (fun h => by rw [h, h7h] at hr6; norm_num at hr6)
  have hr7_gt : 7 / 2 < r₇ := lt_of_le_of_ne hr7_lo (fun h => by rw [← h, h7h] at hr₇; norm_num at hr₇)
  exact ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇,
    hr1_lt.trans hr2_gt, hr2_lt.trans hr3_gt, hr3_lt.trans hr4_gt,
    hr4_lt.trans hr5_gt, hr5_lt.trans hr6_gt, hr6_lt.trans hr7_gt,
    hr1, hr2, hr3, hr4, hr5, hr6, hr₇⟩

/-! ### 5. Dedekind Mod-2 Obstruction ($D_2 = 11021$, $(1, 2, 2, 2)$ Splitting) -/

private lemma mod2_quad_irreducible7 :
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

private lemma monic_quad_mod2_unique_irreducible7 (q : Polynomial (ZMod 2))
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
      · have := natDegree_eq_zero_of_isUnit hX; simp at this
  · exfalso
    have hfac : X ^ 2 + C (1 : ZMod 2) * X + C 0 = X * (X + 1) := by simp; ring
    rw [hfac] at hq_irr
    rcases hq_irr.isUnit_or_isUnit rfl with hX | hX
    · have := natDegree_eq_zero_of_isUnit hX; simp at this
    · have := natDegree_eq_zero_of_isUnit hX; simp at this
  · simp

theorem dedekind_mod2_obstruction_D7 :
    11021 % 8 = 5 ∧
    Irreducible (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ∧
    (∀ q₁ q₂ q₃ : Polynomial (ZMod 2),
      q₁.Monic → q₁.natDegree = 2 → Irreducible q₁ →
      q₂.Monic → q₂.natDegree = 2 → Irreducible q₂ →
      q₃.Monic → q₃.natDegree = 2 → Irreducible q₃ →
      q₁ = q₂ ∧ q₂ = q₃) := by
  refine ⟨by norm_num, mod2_quad_irreducible7,
    fun q₁ q₂ q₃ h1m h1d h1i h2m h2d h2i h3m h3d h3i => ?_⟩
  rw [monic_quad_mod2_unique_irreducible7 q₁ h1m h1d h1i,
      monic_quad_mod2_unique_irreducible7 q₂ h2m h2d h2i,
      monic_quad_mod2_unique_irreducible7 q₃ h3m h3d h3i]
  exact ⟨rfl, rfl⟩

end DarmonVonkH11021Septic

end Bsd389a1
