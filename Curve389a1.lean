/-
  Curve389a1.lean
  Lean 4 + Mathlib formalization for Cremona 389a1:
      E : y^2 + y = x^3 + x^2 - 2x   (conductor N = 389, rank r = 2)
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BSD.Curve389a1

open WeierstrassCurve

/-- Minimal Weierstrass model of Cremona 389a1 over ℚ: y² + y = x³ + x² - 2x. -/
def W389a1 : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 1
  a₃ := 1
  a₄ := -2
  a₆ := 0

/-- The minimal discriminant of 389a1 is Δ = 389. -/
lemma disc_W389a1 : W389a1.Δ = 389 := by
  simp [W389a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- Since Δ = 389 ≠ 0 in ℚ, W389a1 is a smooth elliptic curve. -/
lemma disc_ne_zero : W389a1.Δ ≠ 0 := by
  rw [disc_W389a1]
  norm_num

/-- Alias for the elliptic curve 389a1 over ℚ. -/
def E389a1 : WeierstrassCurve ℚ := W389a1

/-! ### 1. Exact Rational Points P = (0, 0), Q = (-1, 1), and R = (1, 0) -/

/-- Verify P = (0, 0) is a smooth rational point on 389a1. -/
lemma P_nonsingular : E389a1.toAffine.Nonsingular 0 0 := by
  refine ⟨?_, Or.inr ?_⟩
  · simp [E389a1, W389a1, WeierstrassCurve.Affine.Equation,
          WeierstrassCurve.Affine.polynomial, Polynomial.evalEval]
  · simp [E389a1, W389a1, WeierstrassCurve.Affine.polynomialY, Polynomial.evalEval]

/-- Verify Q = (-1, 1) is a smooth rational point on 389a1. -/
lemma Q_nonsingular : E389a1.toAffine.Nonsingular (-1) 1 := by
  refine ⟨?_, Or.inr ?_⟩
  · simp [E389a1, W389a1, WeierstrassCurve.Affine.Equation,
          WeierstrassCurve.Affine.polynomial, Polynomial.evalEval]
    norm_num
  · simp [E389a1, W389a1, WeierstrassCurve.Affine.polynomialY, Polynomial.evalEval]
    norm_num

/-- Verify R = (1, 0) is a smooth rational point on 389a1. -/
lemma R_nonsingular : E389a1.toAffine.Nonsingular 1 0 := by
  refine ⟨?_, Or.inr ?_⟩
  · simp [E389a1, W389a1, WeierstrassCurve.Affine.Equation,
          WeierstrassCurve.Affine.polynomial, Polynomial.evalEval]
    norm_num
  · simp [E389a1, W389a1, WeierstrassCurve.Affine.polynomialY, Polynomial.evalEval]

/-- The rational points P = (0, 0), Q = (-1, 1), and R = (1, 0) in E389a1(ℚ). -/
def P : E389a1.toAffine.Point := .some 0 0 P_nonsingular
def Q : E389a1.toAffine.Point := .some (-1) 1 Q_nonsingular
def R : E389a1.toAffine.Point := .some 1 0 R_nonsingular

/-- Verify P + Q = (1, 0) under Mathlib's chord-and-tangent group law. -/
lemma P_add_Q_eq : P + Q = R := by
  have hx : (0 : ℚ) ≠ -1 := by norm_num
  rw [P, Q, R, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E389a1, W389a1, hx, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY]

/-! ### 2. Local Point Counts & Torsion-Bounding Lemma -/

instance : Fact (Nat.Prime 3) := ⟨by decide⟩
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Reduction of 389a1 modulo a prime p (smooth for every p ≠ 389). -/
def W389a1_mod (p : ℕ) [Fact p.Prime] : WeierstrassCurve (ZMod p) where
  a₁ := 0
  a₂ := 1
  a₃ := 1
  a₄ := -2
  a₆ := 0

/-- Decidable characterization of nonsingular affine points on W389a1_mod p. -/
lemma nonsingular_mod_iff (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    (W389a1_mod p).toAffine.Nonsingular x y ↔
      y ^ 2 + y - (x ^ 3 + x ^ 2 - 2 * x) = 0 ∧
        (-(3 * x ^ 2 + 2 * x - 2) ≠ 0 ∨ 2 * y + 1 ≠ 0) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
  dsimp [W389a1_mod, WeierstrassCurve.toAffine]
  have h_eq : y ^ 2 + 0 * x * y + 1 * y - (x ^ 3 + 1 * x ^ 2 + (-2) * x + 0) =
      y ^ 2 + y - (x ^ 3 + x ^ 2 - 2 * x) := by ring
  have h_dx : 0 * y - (3 * x ^ 2 + 2 * 1 * x + (-2)) = -(3 * x ^ 2 + 2 * x - 2) := by ring
  have h_dy : 2 * y + 0 * x + 1 = 2 * y + 1 := by ring
  rw [h_eq, h_dx, h_dy]

/-- Equivalence between affine points on W389a1_mod p and a finite decidable subtype. -/
def pointEquiv (p : ℕ) [Fact p.Prime] :
    (W389a1_mod p).toAffine.Point ≃
      Option { xy : ZMod p × ZMod p //
        xy.2 ^ 2 + xy.2 - (xy.1 ^ 3 + xy.1 ^ 2 - 2 * xy.1) = 0 ∧
          (-(3 * xy.1 ^ 2 + 2 * xy.1 - 2) ≠ 0 ∨ 2 * xy.2 + 1 ≠ 0) } where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), (nonsingular_mod_iff p x y).mp h⟩
  invFun
    | none => .zero
    | some ⟨(x, y), h⟩ => .some x y ((nonsingular_mod_iff p x y).mpr h)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟨_, _⟩, _⟩) <;> rfl

/-- Local point counts at good primes p = 3, 5, 7 proved mechanically by `decide`. -/
lemma card_mod_3 : Nat.card (W389a1_mod 3).toAffine.Point = 6 := by
  rw [Nat.card_congr (pointEquiv 3), Nat.card_eq_fintype_card]
  decide

lemma card_mod_5 : Nat.card (W389a1_mod 5).toAffine.Point = 9 := by
  rw [Nat.card_congr (pointEquiv 5), Nat.card_eq_fintype_card]
  decide

lemma card_mod_7 : Nat.card (W389a1_mod 7).toAffine.Point = 13 := by
  rw [Nat.card_congr (pointEquiv 7), Nat.card_eq_fintype_card]
  decide

/--
Good-reduction torsion injection: for any odd good prime p ≠ 389,
|E(ℚ)_tors| divides #E(𝔽_p).
-/
theorem tors_card_dvd_good_reduction
    (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (hp_good : p ≠ 389)
    (T : ℕ) (hT : T = Nat.card (AddCommGroup.torsion E389a1.toAffine.Point)) :
    T ∣ Nat.card (W389a1_mod p).toAffine.Point := by
  -- Remaining research milestone: formal-group injectivity for odd good primes.
  sorry

/-- Arithmetic core: gcd(6, gcd(9, 13)) = 1. -/
lemma gcd_6_9_13 : Nat.gcd 6 (Nat.gcd 9 13) = 1 := by decide

/-- Main Corollary: E389a1(ℚ) has trivial torsion subgroup (|E389a1(ℚ)_tors| = 1). -/
theorem trivial_torsion_389a1 :
    Nat.card (AddCommGroup.torsion E389a1.toAffine.Point) = 1 := by
  set T := Nat.card (AddCommGroup.torsion E389a1.toAffine.Point) with hT
  have h3 : T ∣ 6 := by
    rw [← card_mod_3]
    exact tors_card_dvd_good_reduction 3 (by decide) (by decide) T hT
  have h5 : T ∣ 9 := by
    rw [← card_mod_5]
    exact tors_card_dvd_good_reduction 5 (by decide) (by decide) T hT
  have h7 : T ∣ 13 := by
    rw [← card_mod_7]
    exact tors_card_dvd_good_reduction 7 (by decide) (by decide) T hT
  have h1 : T ∣ 1 := by
    rw [← gcd_6_9_13]
    exact Nat.dvd_gcd h3 (Nat.dvd_gcd h5 h7)
  exact Nat.eq_one_of_dvd_one h1

end BSD.Curve389a1
