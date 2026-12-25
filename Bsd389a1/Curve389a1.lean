import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cremona 389a1: Elliptic Curve `y^2 + y = x^3 + x^2 - 2x`

Formalization of Cremona 389a1 (conductor `N = 389`, rank `r = 2`):
- Minimal Weierstrass model `E389a1` over `ℚ` and its discriminant `Δ = 389`
- Independent rational generators `P1 = (-1, 1)` and `P2 = (0, 0)`
- Exact chord-and-tangent arithmetic (`2*P1`, `2*P2`, `P1 + P2`, `P1 - P2`)
- Finite-field point counts over `𝔽_2`, `𝔽_3`, `𝔽_5`, `𝔽_7`
-/

namespace Bsd389a1

open WeierstrassCurve

/-- Minimal Weierstrass model of Cremona 389a1 over `ℚ`: `y² + y = x³ + x² - 2x`. -/
def E389a1 : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 1
  a₃ := 1
  a₄ := -2
  a₆ := 0

/-- The minimal discriminant of Cremona 389a1 is `Δ = 389`. -/
theorem E389a1_discriminant : E389a1.Δ = 389 := by
  simp [E389a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- Since `Δ = 389 ≠ 0` in `ℚ`, `E389a1` is nonsingular (smooth) over `ℚ`. -/
theorem E389a1_disc_ne_zero : E389a1.Δ ≠ 0 := by
  rw [E389a1_discriminant]
  norm_num

section RationalPoints

private lemma nonsingular_of_eq {x y : ℚ}
    (heq : y ^ 2 + y - (x ^ 3 + x ^ 2 - 2 * x) = 0)
    (hns : -(3 * x ^ 2 + 2 * x - 2) ≠ 0 ∨ 2 * y + 1 ≠ 0) :
    E389a1.toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
  dsimp [E389a1, WeierstrassCurve.toAffine]
  have h1 : y ^ 2 + 0 * x * y + 1 * y - (x ^ 3 + 1 * x ^ 2 + (-2) * x + 0) = 0 := by
    linear_combination heq
  refine ⟨h1, ?_⟩
  rcases hns with hx | hy
  · left
    rwa [show (0 : ℚ) * y - (3 * x ^ 2 + 2 * 1 * x + (-2)) = -(3 * x ^ 2 + 2 * x - 2) by ring]
  · right
    rwa [show (2 : ℚ) * y + 0 * x + 1 = 2 * y + 1 by ring]

/-- Verification that `P1 = (-1, 1)` satisfies the Weierstrass equation of `E389a1`. -/
theorem P1_on_curve : (1 : ℚ) ^ 2 + 1 = (-1 : ℚ) ^ 3 + (-1 : ℚ) ^ 2 - 2 * (-1) := by
  norm_num

/-- Verification that `P2 = (0, 0)` satisfies the Weierstrass equation of `E389a1`. -/
theorem P2_on_curve : (0 : ℚ) ^ 2 + 0 = (0 : ℚ) ^ 3 + (0 : ℚ) ^ 2 - 2 * 0 := by
  norm_num

lemma P1_nonsingular : E389a1.toAffine.Nonsingular (-1) 1 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P2_nonsingular : E389a1.toAffine.Nonsingular 0 0 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma two_P1_nonsingular : E389a1.toAffine.Nonsingular (10 / 9) (-35 / 27) :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma two_P2_nonsingular : E389a1.toAffine.Nonsingular 3 5 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P1_add_P2_nonsingular : E389a1.toAffine.Nonsingular 1 0 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P1_sub_P2_nonsingular : E389a1.toAffine.Nonsingular 4 8 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

/-- Generator `P1 = (-1, 1)` in `E389a1(ℚ)`. -/
def P1 : E389a1.toAffine.Point := .some (-1) 1 P1_nonsingular

/-- Generator `P2 = (0, 0)` in `E389a1(ℚ)`. -/
def P2 : E389a1.toAffine.Point := .some 0 0 P2_nonsingular

/-- Exact doubling: `P1 + P1 = (10 / 9, -35 / 27)`. -/
theorem two_P1_eq :
    P1 + P1 = .some (10 / 9) (-35 / 27) two_P1_nonsingular := by
  have hy : (1 : ℚ) ≠ E389a1.toAffine.negY (-1) 1 := by
    simp [E389a1, WeierstrassCurve.Affine.negY]
    norm_num
  rw [P1, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E389a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact doubling: `P2 + P2 = (3, 5)`. -/
theorem two_P2_eq :
    P2 + P2 = .some 3 5 two_P2_nonsingular := by
  have hy : (0 : ℚ) ≠ E389a1.toAffine.negY 0 0 := by
    simp [E389a1, WeierstrassCurve.Affine.negY]
  rw [P2, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E389a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact addition: `P1 + P2 = (1, 0)`. -/
theorem P1_add_P2_eq :
    P1 + P2 = .some 1 0 P1_add_P2_nonsingular := by
  have hx : (-1 : ℚ) ≠ 0 := by norm_num
  rw [P1, P2, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E389a1, hx, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY]

/-- Exact subtraction: `P1 - P2 = (4, 8)`. -/
theorem P1_sub_P2_eq :
    P1 - P2 = .some 4 8 P1_sub_P2_nonsingular := by
  have hx : (-1 : ℚ) ≠ 0 := by norm_num
  rw [sub_eq_add_neg, P1, P2, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.add_of_X_ne hx,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E389a1, hx, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

end RationalPoints

section FiniteFieldCounts

instance : Fact (Nat.Prime 2) := ⟨by decide⟩
instance : Fact (Nat.Prime 3) := ⟨by decide⟩
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Reduction of `E389a1` modulo a prime `p` (smooth for every `p ≠ 389`). -/
def E389a1_mod (p : ℕ) [Fact p.Prime] : WeierstrassCurve (ZMod p) where
  a₁ := 0
  a₂ := 1
  a₃ := 1
  a₄ := -2
  a₆ := 0

/-- Decidable characterization of nonsingular affine points on `E389a1_mod p`. -/
lemma nonsingular_mod_iff (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    (E389a1_mod p).toAffine.Nonsingular x y ↔
      y ^ 2 + y - (x ^ 3 + x ^ 2 - 2 * x) = 0 ∧
        (-(3 * x ^ 2 + 2 * x - 2) ≠ 0 ∨ 2 * y + 1 ≠ 0) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
  dsimp [E389a1_mod, WeierstrassCurve.toAffine]
  have h_eq : y ^ 2 + 0 * x * y + 1 * y - (x ^ 3 + 1 * x ^ 2 + (-2) * x + 0) =
      y ^ 2 + y - (x ^ 3 + x ^ 2 - 2 * x) := by ring
  have h_dx : 0 * y - (3 * x ^ 2 + 2 * 1 * x + (-2)) = -(3 * x ^ 2 + 2 * x - 2) := by ring
  have h_dy : 2 * y + 0 * x + 1 = 2 * y + 1 := by ring
  rw [h_eq, h_dx, h_dy]

/-- Equivalence between `E389a1_mod p` affine points (plus infinity) and a decidable subtype. -/
def pointEquiv (p : ℕ) [Fact p.Prime] :
    (E389a1_mod p).toAffine.Point ≃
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

/-- `#E(𝔽_2) = 5` (so `a_2 = 2 + 1 - 5 = -2`). -/
theorem count_mod_2 : Nat.card (E389a1_mod 2).toAffine.Point = 5 := by
  rw [Nat.card_congr (pointEquiv 2), Nat.card_eq_fintype_card]
  decide

/-- `#E(𝔽_3) = 6` (so `a_3 = 3 + 1 - 6 = -2`). -/
theorem count_mod_3 : Nat.card (E389a1_mod 3).toAffine.Point = 6 := by
  rw [Nat.card_congr (pointEquiv 3), Nat.card_eq_fintype_card]
  decide

/-- `#E(𝔽_5) = 9` (so `a_5 = 5 + 1 - 9 = -3`). -/
theorem count_mod_5 : Nat.card (E389a1_mod 5).toAffine.Point = 9 := by
  rw [Nat.card_congr (pointEquiv 5), Nat.card_eq_fintype_card]
  decide

/-- `#E(𝔽_7) = 13` (so `a_7 = 7 + 1 - 13 = -5`). -/
theorem count_mod_7 : Nat.card (E389a1_mod 7).toAffine.Point = 13 := by
  rw [Nat.card_congr (pointEquiv 7), Nat.card_eq_fintype_card]
  decide

/-- Coprimality of `#E(𝔽_2) = 5` and `#E(𝔽_3) = 6`, forcing trivial rational torsion. -/
theorem gcd_5_6 : Nat.gcd 5 6 = 1 := by decide

end FiniteFieldCounts

end Bsd389a1
