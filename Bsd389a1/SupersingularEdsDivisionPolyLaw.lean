import Bsd389a1.SupersingularSignedRegulatorMatrixLaw

/-!
# Division-Polynomial / EDS Identities on Congruent Number Curves

Formalizes the exact homogeneous division-polynomial / Elliptic Divisibility Sequence (EDS)
identities on congruent number curves
  `E_n : y^2 = x^3 - n^2 * x`
powering the $O(\log p)$ Mazur–Stein–Tate supersingular height engine, together with
the homogeneous scaling laws and supersingular good-reduction witnesses for the Rank-6
(`p = 163`) and Rank-7 (`p = 59`) jumps.
-/

namespace Bsd389a1

section SupersingularEdsDivisionPolyLaw

/-! ### 1. Exact Homogeneous Division Polynomials on `E_n : y^2 = x^3 - n^2 * x` -/

def psi1 {R : Type*} [CommRing R] (_A _B _D _n : R) : R := 1

def psi2 {R : Type*} [CommRing R] (_A B _D _n : R) : R := 2 * B

def psi3 {R : Type*} [CommRing R] (A _B D n : R) : R :=
  3 * A ^ 4 - 6 * n ^ 2 * A ^ 2 * D ^ 4 - n ^ 4 * D ^ 8

def psi4 {R : Type*} [CommRing R] (A B D n : R) : R :=
  4 * B * (A ^ 6 - 5 * n ^ 2 * A ^ 4 * D ^ 4 - 5 * n ^ 4 * A ^ 2 * D ^ 8 + n ^ 6 * D ^ 12)

def phi2 {R : Type*} [CommRing R] (A B D n : R) : R :=
  A * (psi2 A B D n) ^ 2 - (psi1 A B D n) * (psi3 A B D n)

theorem phi2_eq_sq {R : Type*} [CommRing R] (A B D n : R)
    (hcurve : B ^ 2 = A ^ 3 - n ^ 2 * A * D ^ 4) :
    phi2 A B D n = (A ^ 2 + n ^ 2 * D ^ 4) ^ 2 := by
  unfold phi2 psi1 psi2 psi3
  linear_combination (4 * A) * hcurve

theorem double_x_eq_div_poly {K : Type*} [Field K] [CharZero K]
    (A B D n : K) (hD : D ≠ 0) (hB : B ≠ 0)
    (hcurve : B ^ 2 = A ^ 3 - n ^ 2 * A * D ^ 4) :
    let x : K := A / D ^ 2
    let y : K := B / D ^ 3
    let lam : K := (3 * x ^ 2 - n ^ 2) / (2 * y)
    let x2 : K := lam ^ 2 - 2 * x
    x2 = phi2 A B D n / (D ^ 2 * (psi2 A B D n) ^ 2) := by
  intro x y lam x2
  dsimp only [x, y, lam, x2]
  unfold phi2 psi1 psi2 psi3
  have h2B : (2 : K) * B ≠ 0 := mul_ne_zero two_ne_zero hB
  have hy : B / D ^ 3 ≠ 0 := div_ne_zero hB (pow_ne_zero 3 hD)
  have h2y : (2 : K) * (B / D ^ 3) ≠ 0 := mul_ne_zero two_ne_zero hy
  field_simp
  rw [hcurve]
  ring

theorem double_y_eq_div_poly {K : Type*} [Field K] [CharZero K]
    (A B D n : K) (hD : D ≠ 0) (hB : B ≠ 0)
    (hcurve : B ^ 2 = A ^ 3 - n ^ 2 * A * D ^ 4) :
    let x : K := A / D ^ 2
    let y : K := B / D ^ 3
    let lam : K := (3 * x ^ 2 - n ^ 2) / (2 * y)
    let x2 : K := lam ^ 2 - 2 * x
    let y2 : K := lam * (x - x2) - y
    2 * y2 = psi4 A B D n / (D ^ 3 * (psi2 A B D n) ^ 4) := by
  intro x y lam x2 y2
  dsimp only [x, y, lam, x2, y2]
  unfold psi4 psi2
  have h2B : (2 : K) * B ≠ 0 := mul_ne_zero two_ne_zero hB
  have hy : B / D ^ 3 ≠ 0 := div_ne_zero hB (pow_ne_zero 3 hD)
  have h2y : (2 : K) * (B / D ^ 3) ≠ 0 := mul_ne_zero two_ne_zero hy
  field_simp
  have hB4 : B ^ 4 = (A ^ 3 - n ^ 2 * A * D ^ 4) ^ 2 := by
    rw [show B ^ 4 = (B ^ 2) ^ 2 by ring, hcurve]
  rw [hB4, hcurve]
  ring

theorem double_formal_param_t {K : Type*} [Field K] [CharZero K]
    (A B D n : K) (hD : D ≠ 0) (hB : B ≠ 0)
    (hcurve : B ^ 2 = A ^ 3 - n ^ 2 * A * D ^ 4)
    (hpsi4 : psi4 A B D n ≠ 0) :
    let x : K := A / D ^ 2
    let y : K := B / D ^ 3
    let lam : K := (3 * x ^ 2 - n ^ 2) / (2 * y)
    let x2 : K := lam ^ 2 - 2 * x
    let y2 : K := lam * (x - x2) - y;
    -(x2 / y2) = -(2 * D * phi2 A B D n * (psi2 A B D n) ^ 2 / psi4 A B D n) := by
  intro x y lam x2 y2
  have hx2 : x2 = phi2 A B D n / (D ^ 2 * (psi2 A B D n) ^ 2) :=
    double_x_eq_div_poly A B D n hD hB hcurve
  have h2y2 : 2 * y2 = psi4 A B D n / (D ^ 3 * (psi2 A B D n) ^ 4) :=
    double_y_eq_div_poly A B D n hD hB hcurve
  have hy2 : y2 = psi4 A B D n / (2 * D ^ 3 * (psi2 A B D n) ^ 4) := by
    calc
      y2 = (2 * y2) / 2 := by ring
      _ = psi4 A B D n / (2 * D ^ 3 * (psi2 A B D n) ^ 4) := by rw [h2y2]; ring
  have hpsi2 : psi2 A B D n ≠ 0 := by
    unfold psi2
    exact mul_ne_zero two_ne_zero hB
  rw [hx2, hy2]
  field_simp

/-! ### 2. Homogeneous Weight / Scaling Law of `psi2, psi3, psi4` -/

theorem psi_homogeneity {R : Type*} [CommRing R] (c A B D n : R) :
    psi2 (c ^ 2 * A) (c ^ 3 * B) (c * D) n = c ^ 3 * psi2 A B D n ∧
    psi3 (c ^ 2 * A) (c ^ 3 * B) (c * D) n = c ^ 8 * psi3 A B D n ∧
    psi4 (c ^ 2 * A) (c ^ 3 * B) (c * D) n = c ^ 15 * psi4 A B D n := by
  unfold psi2 psi3 psi4
  refine ⟨by ring, by ring, by ring⟩

/-! ### 3. Supersingular Good-Reduction Witnesses for Rank-6 (`p = 163`) and Rank-7 (`p = 59`) Jumps -/

theorem new_wall3_jump_primes :
    Nat.Prime 163 ∧ 163 % 4 = 3 ∧ 6611719866 % 163 ≠ 0 ∧
    Nat.Prime 59 ∧ 59 % 4 = 3 ∧ 797507543735 % 59 ≠ 0 := by
  norm_num

end SupersingularEdsDivisionPolyLaw

end Bsd389a1
