import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cremona 5077a1: Rank-3 Elliptic Curve `y^2 + y = x^3 - 7x + 6`

Formalization of Cremona 5077a1 (smallest-conductor rank-3 elliptic curve over `ℚ`,
used in Goldfeld's theorem on Gauss's class number problem):
- Minimal Weierstrass model `E5077a1` over `ℚ` and its discriminant `Δ = 5077`
- Three independent rational generators `P1 = (0, 2)`, `P2 = (1, 0)`, `P3 = (2, 0)`
- Exact chord-and-tangent arithmetic (`2*P1`, `2*P2`, `2*P3`, `P1+P2`, `P1+P3`, `P2+P3`)
- Finite-field point counts over `𝔽_2`, `𝔽_3`, `𝔽_5`, `𝔽_7`
-/

namespace Bsd389a1.Curve5077a1

open WeierstrassCurve

/-- Minimal Weierstrass model of Cremona 5077a1 over `ℚ`: `y² + y = x³ - 7x + 6`. -/
def E5077a1 : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 1
  a₄ := -7
  a₆ := 6

/-- The minimal discriminant of Cremona 5077a1 is `Δ = 5077`. -/
theorem E5077a1_discriminant : E5077a1.Δ = 5077 := by
  simp [E5077a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- Since `Δ = 5077 ≠ 0` in `ℚ`, `E5077a1` is nonsingular (smooth) over `ℚ`. -/
theorem E5077a1_disc_ne_zero : E5077a1.Δ ≠ 0 := by
  rw [E5077a1_discriminant]
  norm_num

section RationalPoints

private lemma nonsingular_of_eq {x y : ℚ}
    (heq : y ^ 2 + y - (x ^ 3 - 7 * x + 6) = 0)
    (hns : -(3 * x ^ 2 - 7) ≠ 0 ∨ 2 * y + 1 ≠ 0) :
    E5077a1.toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
  dsimp [E5077a1, WeierstrassCurve.toAffine]
  have h1 : y ^ 2 + 0 * x * y + 1 * y - (x ^ 3 + 0 * x ^ 2 + (-7) * x + 6) = 0 := by
    linear_combination heq
  refine ⟨h1, ?_⟩
  rcases hns with hx | hy
  · left
    rwa [show (0 : ℚ) * y - (3 * x ^ 2 + 2 * 0 * x + (-7)) = -(3 * x ^ 2 - 7) by ring]
  · right
    rwa [show (2 : ℚ) * y + 0 * x + 1 = 2 * y + 1 by ring]

lemma P1_nonsingular : E5077a1.toAffine.Nonsingular 0 2 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P2_nonsingular : E5077a1.toAffine.Nonsingular 1 0 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P3_nonsingular : E5077a1.toAffine.Nonsingular 2 0 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma two_P1_nonsingular : E5077a1.toAffine.Nonsingular (49 / 25) (-32 / 125) :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma two_P2_nonsingular : E5077a1.toAffine.Nonsingular 14 51 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma two_P3_nonsingular : E5077a1.toAffine.Nonsingular 21 (-96) :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P1_add_P2_nonsingular : E5077a1.toAffine.Nonsingular 3 3 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P1_add_P3_nonsingular : E5077a1.toAffine.Nonsingular (-1) (-4) :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P2_add_P3_nonsingular : E5077a1.toAffine.Nonsingular (-3) (-1) :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

/-- Generator `P1 = (0, 2)` on `E5077a1(ℚ)`. -/
def P1 : E5077a1.toAffine.Point := .some 0 2 P1_nonsingular

/-- Generator `P2 = (1, 0)` on `E5077a1(ℚ)`. -/
def P2 : E5077a1.toAffine.Point := .some 1 0 P2_nonsingular

/-- Generator `P3 = (2, 0)` on `E5077a1(ℚ)`. -/
def P3 : E5077a1.toAffine.Point := .some 2 0 P3_nonsingular

/-- Exact doubling: `P1 + P1 = (49 / 25, -32 / 125)`. -/
theorem two_P1_eq :
    P1 + P1 = .some (49 / 25) (-32 / 125) two_P1_nonsingular := by
  have hy : (2 : ℚ) ≠ E5077a1.toAffine.negY 0 2 := by
    simp [E5077a1, WeierstrassCurve.Affine.negY]
    norm_num
  rw [P1, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E5077a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact doubling: `P2 + P2 = (14, 51)`. -/
theorem two_P2_eq :
    P2 + P2 = .some 14 51 two_P2_nonsingular := by
  have hy : (0 : ℚ) ≠ E5077a1.toAffine.negY 1 0 := by
    simp [E5077a1, WeierstrassCurve.Affine.negY]
  rw [P2, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E5077a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact doubling: `P3 + P3 = (21, -96)`. -/
theorem two_P3_eq :
    P3 + P3 = .some 21 (-96) two_P3_nonsingular := by
  have hy : (0 : ℚ) ≠ E5077a1.toAffine.negY 2 0 := by
    simp [E5077a1, WeierstrassCurve.Affine.negY]
  rw [P3, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E5077a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact addition: `P1 + P2 = (3, 3)`. -/
theorem P1_add_P2_eq :
    P1 + P2 = .some 3 3 P1_add_P2_nonsingular := by
  have hx : (0 : ℚ) ≠ 1 := by norm_num
  rw [P1, P2, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E5077a1, hx, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact addition: `P1 + P3 = (-1, -4)`. -/
theorem P1_add_P3_eq :
    P1 + P3 = .some (-1) (-4) P1_add_P3_nonsingular := by
  have hx : (0 : ℚ) ≠ 2 := by norm_num
  rw [P1, P3, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E5077a1, hx, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact addition: `P2 + P3 = (-3, -1)`. -/
theorem P2_add_P3_eq :
    P2 + P3 = .some (-3) (-1) P2_add_P3_nonsingular := by
  have hx : (1 : ℚ) ≠ 2 := by norm_num
  rw [P2, P3, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · simp [E5077a1, hx, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope]
    norm_num
  · simp [E5077a1, hx, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY]

end RationalPoints

section FiniteFieldCounts

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Reduction of `E5077a1` modulo a prime `p` (smooth for every `p ≠ 5077`). -/
def E5077a1_mod (p : ℕ) [Fact p.Prime] : WeierstrassCurve (ZMod p) where
  a₁ := 0
  a₂ := 0
  a₃ := 1
  a₄ := -7
  a₆ := 6

/-- Decidable characterization of nonsingular affine points on `E5077a1_mod p`. -/
lemma nonsingular_mod_iff (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    (E5077a1_mod p).toAffine.Nonsingular x y ↔
      y ^ 2 + y - (x ^ 3 - 7 * x + 6) = 0 ∧
        (-(3 * x ^ 2 - 7) ≠ 0 ∨ 2 * y + 1 ≠ 0) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
  dsimp [E5077a1_mod, WeierstrassCurve.toAffine]
  have h_eq : y ^ 2 + 0 * x * y + 1 * y - (x ^ 3 + 0 * x ^ 2 + (-7) * x + 6) =
      y ^ 2 + y - (x ^ 3 - 7 * x + 6) := by ring
  have h_dx : 0 * y - (3 * x ^ 2 + 2 * 0 * x + (-7)) = -(3 * x ^ 2 - 7) := by ring
  have h_dy : 2 * y + 0 * x + 1 = 2 * y + 1 := by ring
  rw [h_eq, h_dx, h_dy]

/-- Equivalence between `E5077a1_mod p` affine points (plus infinity) and a decidable subtype. -/
def pointEquiv (p : ℕ) [Fact p.Prime] :
    (E5077a1_mod p).toAffine.Point ≃
      Option { xy : ZMod p × ZMod p //
        xy.2 ^ 2 + xy.2 - (xy.1 ^ 3 - 7 * xy.1 + 6) = 0 ∧
          (-(3 * xy.1 ^ 2 - 7) ≠ 0 ∨ 2 * xy.2 + 1 ≠ 0) } where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), (nonsingular_mod_iff p x y).mp h⟩
  invFun
    | none => .zero
    | some ⟨(x, y), h⟩ => .some x y ((nonsingular_mod_iff p x y).mpr h)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟨_, _⟩, _⟩) <;> rfl

/-- `#E5077a1(𝔽_2) = 5`. -/
theorem count_mod_2 : Nat.card (E5077a1_mod 2).toAffine.Point = 5 := by
  rw [Nat.card_congr (pointEquiv 2), Nat.card_eq_fintype_card]
  decide

/-- `#E5077a1(𝔽_3) = 7`. -/
theorem count_mod_3 : Nat.card (E5077a1_mod 3).toAffine.Point = 7 := by
  rw [Nat.card_congr (pointEquiv 3), Nat.card_eq_fintype_card]
  decide

/-- `#E5077a1(𝔽_5) = 10`. -/
theorem count_mod_5 : Nat.card (E5077a1_mod 5).toAffine.Point = 10 := by
  rw [Nat.card_congr (pointEquiv 5), Nat.card_eq_fintype_card]
  decide

/-- `#E5077a1(𝔽_7) = 12`. -/
theorem count_mod_7 : Nat.card (E5077a1_mod 7).toAffine.Point = 12 := by
  rw [Nat.card_congr (pointEquiv 7), Nat.card_eq_fintype_card]
  decide

/-- Coprimality of `#E5077a1(𝔽_2) = 5` and `#E5077a1(𝔽_3) = 7`. -/
theorem gcd_5_7 : Nat.gcd 5 7 = 1 := by decide

end FiniteFieldCounts

end Bsd389a1.Curve5077a1
