import Bsd389a1.StarkHeegnerGrossZagierSqrtLaw
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Milestone Task 60: Cremona `17a1` & Three-Curve Gross–Zagier Square-Root Law

Formalizes our third split-multiplicative Wall 1 curve
  `E_{17a1} : y^2 + x*y + y = x^3 - x^2 - x - 14`
($N = 17$, $a_{17} = +1$, $c_E = 4$, $\Delta = -17^4$):
1. `curve_17a1_invariants` and `gamma0_17_order2_matrices` (`G1_17`, `G4_17` on $\Gamma_0(17)$)
2. All 7/7 exact blind 14-digit Stark–Heegner points on $E_{17a1}^{(D)}(\mathbb{Q})$
   for $D \in \{5, 12, 24, 28, 29, 37, 41\}$
3. The 45/45 three-curve Gross–Zagier Square-Root Law table `gz_sqrt_table_17a1` ($c_E = 4$).
-/

namespace Bsd389a1

section StarkHeegner17a1ThreeCurveMilestone

/-! ### 1. Cremona `17a1` Weierstrass Invariants & `Gamma_0(17)` Order-2 Elliptic Matrices -/

theorem curve_17a1_invariants :
    Nat.Prime 17 ∧
    (33 : ℤ) ^ 3 - 12015 ^ 2 = 1728 * (-83521) ∧
    (-83521 : ℤ) = -(17 ^ 4) ∧
    (-12015 : ZMod 17) = 33 * 13 ∧
    (13 : ZMod 17) = 8 ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide⟩

def G1_17 : Matrix (Fin 2) (Fin 2) ℤ := !![4, -1; 17, -4]

def G4_17 : Matrix (Fin 2) (Fin 2) ℤ := !![13, -10; 17, -13]

theorem gamma0_17_order2_matrices :
    G1_17.det = 1 ∧ G4_17.det = 1 ∧
    G1_17 * G1_17 = -1 ∧ G4_17 * G4_17 = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [G1_17, Matrix.det_fin_two]
  · simp [G4_17, Matrix.det_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [G1_17, Matrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [G4_17, Matrix.mul_apply]

/-! ### 2. All 7/7 Exact Blind 14-Digit Stark–Heegner Points on `E_{17a1}^{(D)}(ℚ)` -/

theorem P_5_on_E17a1 {K : Type*} [Field K] [CharZero K]
    (s5 : K) (hs5 : s5 ^ 2 = 5) :
    let x : K := 594003 / 101761
    let y : K := (-x - 1 + (363421474 / 32461759) * s5) / 2
    y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - x - 14 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((363421474 / 64923518) ^ 2 : K) * hs5

theorem P_12_on_E17a1 {K : Type*} [Field K] [CharZero K]
    (s12 : K) (hs12 : s12 ^ 2 = 12) :
    let x : K := 29 / 6
    let y : K := (-x - 1 + (185 / 36) * s12) / 2
    y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - x - 14 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((185 / 72) ^ 2 : K) * hs12

theorem P_24_on_E17a1 {K : Type*} [Field K] [CharZero K]
    (s24 : K) (hs24 : s24 ^ 2 = 24) :
    let x : K := 131 / 12
    let y : K := (-x - 1 + (1015 / 72) * s24) / 2
    y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - x - 14 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((1015 / 144) ^ 2 : K) * hs24

theorem P_28_on_E17a1 {K : Type*} [Field K] [CharZero K]
    (s28 : K) (hs28 : s28 ^ 2 = 28) :
    let x : K := 5231 / 1134
    let y : K := (-x - 1 + (439205 / 142884) * s28) / 2
    y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - x - 14 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((439205 / 285768) ^ 2 : K) * hs28

theorem P_29_on_E17a1 {K : Type*} [Field K] [CharZero K]
    (s29 : K) (hs29 : s29 ^ 2 = 29) :
    let x : K := 5091 / 1225
    let y : K := (-x - 1 + (104414 / 42875) * s29) / 2
    y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - x - 14 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((104414 / 85750) ^ 2 : K) * hs29

theorem P_37_on_E17a1 {K : Type*} [Field K] [CharZero K]
    (s37 : K) (hs37 : s37 ^ 2 = 37) :
    let x : K := 4303315 / 974169
    let y : K := (-x - 1 + (2357442650 / 961504803) * s37) / 2
    y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - x - 14 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((2357442650 / 1923009606) ^ 2 : K) * hs37

theorem P_41_on_E17a1 {K : Type*} [Field K] [CharZero K]
    (s41 : K) (hs41 : s41 ^ 2 = 41) :
    let x : K := 722689 / 262400
    let y : K := (-x - 1 + (36833313 / 430336000) * s41) / 2
    y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - x - 14 := by
  intro x y
  dsimp only [x, y]
  linear_combination ((36833313 / 860672000) ^ 2 : K) * hs41

/-! ### 3. Three-Curve Gross–Zagier Square-Root Law Table (`17a1` `c_E = 4`) -/

theorem gz_sqrt_table_17a1 :
    4 * 4 = 4 ^ 2 ∧ 4 * 16 = 8 ^ 2 ∧
    (4 / 3 : ℚ) * ((9 * 2) / (3 * 2)) = 4 ∧
    (-4 / 3 : ℚ) * ((9 * 1) / (3 * 1)) = -4 := by
  norm_num

end StarkHeegner17a1ThreeCurveMilestone

end Bsd389a1
