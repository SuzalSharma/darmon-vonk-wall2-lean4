import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic
import Bsd389a1.CongruentTriangle

/-!
# Fermat's Right Triangle Theorem and `n = 1` is Not a Congruent Number

We formalize Fermat's Right Triangle Theorem via infinite descent:
there are no positive integers `x, y, z` satisfying `x ^ 4 - y ^ 4 = z ^ 2`
(equivalently `x ^ 4 = y ^ 4 + z ^ 2`), and deduce that `1` is not a
congruent number (and `y ^ 2 = x ^ 3 - x` has no rational points with `y ≠ 0`).
-/

namespace Bsd389a1

section Helpers

private lemma sq_of_coprime_pos {a b c : ℤ} (ha : 0 < a) (h : Int.gcd a b = 1)
    (heq : a * b = c ^ 2) : ∃ a0 : ℤ, 0 < a0 ∧ a = a0 ^ 2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_gcd_eq_one h heq
  · have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hr
      omega
    refine ⟨|r|, abs_pos.mpr hr0, ?_⟩
    rw [hr, sq_abs]
  · have hle : a ≤ 0 := by
      rw [hr]
      exact neg_nonpos.mpr (sq_nonneg r)
    omega

private lemma sq_emod_two (a : ℤ) : a ^ 2 % 2 = a % 2 := by
  rcases Int.emod_two_eq_zero_or_one a with h | h <;> rw [sq, Int.mul_emod, h] <;> decide

private lemma pow4_emod_two (a : ℤ) : a ^ 4 % 2 = a % 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_emod_two, sq_emod_two]

private lemma int_sq_mod_four_ne_three (z : ℤ) : z ^ 2 % 4 ≠ 3 := by
  have h : ∀ z4 : ZMod 4, z4 ^ 2 ≠ 3 := by decide
  intro hz
  apply h (z : ZMod 4)
  have hz' : ((z ^ 2 : ℤ) : ZMod 4) = ((3 : ℤ) : ZMod 4) := by
    rw [ZMod.intCast_eq_intCast_iff']
    simpa using hz
  simpa using hz'

private lemma pow4_sub_pow4_mod_four_of_even_odd {x y : ℤ} (hx : x % 2 = 0)
    (hy : y % 2 = 1) : (x ^ 4 - y ^ 4) % 4 = 3 := by
  have hx' : (x : ZMod 4) = 0 ∨ (x : ZMod 4) = 2 := by
    rcases Int.dvd_of_emod_eq_zero hx with ⟨k, rfl⟩
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · left
      rcases Int.dvd_of_emod_eq_zero hk with ⟨m, rfl⟩
      push_cast
      have h4 : (4 : ZMod 4) = 0 := by decide
      linear_combination (m : ZMod 4) * h4
    · right
      have hk' : k = 2 * (k / 2) + 1 := by omega
      rw [hk']
      push_cast
      have h4 : (4 : ZMod 4) = 0 := by decide
      linear_combination ((k / 2 : ℤ) : ZMod 4) * h4
  have hy' : (y : ZMod 4) = 1 ∨ (y : ZMod 4) = 3 := by
    rcases Int.emod_two_eq_zero_or_one (y / 2) with hk | hk
    · left
      have : y = 4 * ((y / 2) / 2) + 1 := by omega
      rw [this]
      push_cast
      have h4 : (4 : ZMod 4) = 0 := by decide
      linear_combination (((y / 2) / 2 : ℤ) : ZMod 4) * h4
    · right
      have : y = 4 * ((y / 2) / 2) + 3 := by omega
      rw [this]
      push_cast
      have h4 : (4 : ZMod 4) = 0 := by decide
      linear_combination (((y / 2) / 2 : ℤ) : ZMod 4) * h4
  have hmod : ((x ^ 4 - y ^ 4 : ℤ) : ZMod 4) = ((3 : ℤ) : ZMod 4) := by
    push_cast
    rcases hx' with hx0 | hx0 <;> rcases hy' with hy0 | hy0 <;>
      rw [hx0, hy0] <;> decide
  rw [ZMod.intCast_eq_intCast_iff'] at hmod
  simpa using hmod

end Helpers

/-- Positive integer solutions to Fermat's right-triangle equation `x^4 - y^4 = z^2`. -/
def FermatRight (x y z : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 4 - y ^ 4 = z ^ 2

namespace FermatRight

/-- Minimal positive solution (minimizing `x`). -/
def Minimal (x y z : ℤ) : Prop :=
  FermatRight x y z ∧ ∀ x' y' z' : ℤ, FermatRight x' y' z' → x ≤ x'

private lemma exists_minimal {x y z : ℤ} (h : FermatRight x y z) :
    ∃ x0 y0 z0 : ℤ, Minimal x0 y0 z0 := by
  classical
  let S : Set ℕ := { n | ∃ y' z' : ℤ, FermatRight (n : ℤ) y' z' }
  have hS : S.Nonempty := ⟨x.natAbs, y, z, by rwa [Int.natAbs_of_nonneg h.1.le]⟩
  obtain ⟨y0, z0, h0⟩ := Nat.find_spec hS
  refine ⟨(Nat.find hS : ℤ), y0, z0, h0, ?_⟩
  intro x' y' z' hx'
  have hmem : x'.natAbs ∈ S := ⟨y', z', by rwa [Int.natAbs_of_nonneg hx'.1.le]⟩
  have hle : Nat.find hS ≤ x'.natAbs := Nat.find_min' hS hmem
  have hx'0 : 0 ≤ x' := hx'.1.le
  omega

private lemma Minimal.coprime {x y z : ℤ} (h : Minimal x y z) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
  obtain ⟨x1, rfl⟩ := Int.natCast_dvd.mpr hpx
  obtain ⟨y1, rfl⟩ := Int.natCast_dvd.mpr hpy
  have hpz : (p : ℤ) ^ 2 ∣ z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← h.1.2.2.2]
    exact ⟨x1 ^ 4 - y1 ^ 4, by ring⟩
  obtain ⟨z1, rfl⟩ := hpz
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  have hx1 : 0 < x1 := pos_of_mul_pos_right h.1.1 hp_pos.le
  have hy1 : 0 < y1 := pos_of_mul_pos_right h.1.2.1 hp_pos.le
  have hz1 : 0 < z1 := pos_of_mul_pos_right h.1.2.2.1 hp2_pos.le
  have heq1 : x1 ^ 4 - y1 ^ 4 = z1 ^ 2 := by
    have h4 : (p : ℤ) ^ 4 ≠ 0 := pow_ne_zero 4 hp_pos.ne'
    apply (mul_right_inj' h4).mp
    linear_combination h.1.2.2.2
  have hle := h.2 x1 y1 z1 ⟨hx1, hy1, hz1, heq1⟩
  have hp1 : 1 < (p : ℤ) := by exact_mod_cast hp.one_lt
  nlinarith

private lemma Minimal.x_odd {x y z : ℤ} (h : Minimal x y z) : x % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · exfalso
    rcases Int.emod_two_eq_zero_or_one y with hy | hy
    · have h2 : (2 : ℤ) ∣ Int.gcd x y :=
        Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero hx) (Int.dvd_of_emod_eq_zero hy)
      rw [Int.isCoprime_iff_gcd_eq_one.mp h.coprime] at h2
      omega
    · have h3 : (x ^ 4 - y ^ 4) % 4 = 3 := pow4_sub_pow4_mod_four_of_even_odd hx hy
      rw [h.1.2.2.2] at h3
      exact int_sq_mod_four_ne_three z h3
  · exact hx

end FermatRight

section Descent

private lemma descent_odd_odd {x y z : ℤ} (h : FermatRight x y z)
    (hcop : IsCoprime x y) (hx : x % 2 = 1) (hy : y % 2 = 1) :
    ∃ p q w : ℤ, FermatRight p q w ∧ p < x := by
  have hu_even : (x ^ 2 + y ^ 2) % 2 = 0 := by
    rw [Int.add_emod, sq_emod_two, sq_emod_two, hx, hy]
    decide
  have hv_even : (x ^ 2 - y ^ 2) % 2 = 0 := by
    rw [Int.sub_emod, sq_emod_two, sq_emod_two, hx, hy]
    decide
  obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hu_even
  obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero hv_even
  have hu_pos : 0 < u := by nlinarith [h.1, h.2.1]
  have hv_pos : 0 < v := by
    have hxy4 : y ^ 4 < x ^ 4 := by nlinarith [h.2.2.1, h.2.2.2]
    have hxy2 : y ^ 2 < x ^ 2 := by nlinarith [h.1, h.2.1]
    linarith
  have hz_even : z % 2 = 0 := by
    have hz2 : z ^ 2 = 4 * (u * v) := by
      calc
        z ^ 2 = x ^ 4 - y ^ 4 := h.2.2.2.symm
        _ = (x ^ 2 + y ^ 2) * (x ^ 2 - y ^ 2) := by ring
        _ = (2 * u) * (2 * v) := by rw [hu, hv]
        _ = 4 * (u * v) := by ring
    have h2z2 : 2 ∣ z ^ 2 := ⟨2 * (u * v), by linarith⟩
    exact Int.emod_eq_zero_of_dvd (Int.Prime.dvd_pow' Nat.prime_two h2z2)
  obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero hz_even
  have hw_pos : 0 < w := by linarith [h.2.2.1]
  have huv_eq : u * v = w ^ 2 := by
    apply (mul_right_inj' (by decide : (4 : ℤ) ≠ 0)).mp
    calc
      4 * (u * v) = (2 * u) * (2 * v) := by ring
      _ = (x ^ 2 + y ^ 2) * (x ^ 2 - y ^ 2) := by rw [← hu, ← hv]
      _ = x ^ 4 - y ^ 4 := by ring
      _ = z ^ 2 := h.2.2.2
      _ = (2 * w) ^ 2 := by rw [hw]
      _ = 4 * w ^ 2 := by ring
  have huv_cop : Int.gcd u v = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    have h2xy : IsCoprime (x ^ 2) (y ^ 2) := hcop.pow
    rw [IsCoprime] at h2xy ⊢
    obtain ⟨a, b, hab⟩ := h2xy
    refine ⟨a + b, a - b, ?_⟩
    have hsum : u + v = x ^ 2 := by linarith
    have hdiff : u - v = y ^ 2 := by linarith
    linear_combination a * hsum + b * hdiff + hab
  obtain ⟨p, hp_pos, rfl⟩ := sq_of_coprime_pos hu_pos huv_cop huv_eq
  obtain ⟨q, hq_pos, rfl⟩ :=
    sq_of_coprime_pos hv_pos (by rw [Int.gcd_comm]; exact huv_cop) (by rw [mul_comm]; exact huv_eq)
  have hnew : p ^ 4 - q ^ 4 = (x * y) ^ 2 := by
    calc
      p ^ 4 - q ^ 4 = (p ^ 2 + q ^ 2) * (p ^ 2 - q ^ 2) := by ring
      _ = x ^ 2 * y ^ 2 := by rw [show p ^ 2 + q ^ 2 = x ^ 2 by linarith,
          show p ^ 2 - q ^ 2 = y ^ 2 by linarith]
      _ = (x * y) ^ 2 := by ring
  have hpx : p < x := by
    have hp2x2 : p ^ 2 < x ^ 2 := by nlinarith [h.2.1]
    nlinarith [h.1, hp_pos]
  exact ⟨p, q, x * y, ⟨hp_pos, hq_pos, mul_pos h.1 h.2.1, hnew⟩, hpx⟩

private lemma descent_odd_even_step {u v x y : ℤ} (hpt : PythagoreanTriple u v x)
    (hcop : Int.gcd u v = 1) (hu_odd : u % 2 = 1) (hx : 0 < x) (hu : 0 < u) (hv : 0 < v)
    (hy : 0 < y) (hyv : 2 * u * v = y ^ 2) :
    ∃ j k i : ℤ, FermatRight j k i ∧ j < x := by
  obtain ⟨r, s, hr_eq, hs_eq, hx_eq, hrs_cop, _, hr_nonneg⟩ :=
    hpt.coprime_classification' hcop hu_odd hx
  have hr_pos : 0 < r := by
    apply lt_of_le_of_ne hr_nonneg
    rintro rfl
    simp at hs_eq
    omega
  have hs_pos : 0 < s := by
    have : 0 < 2 * r * s := by linarith
    nlinarith
  have hy_even : y % 2 = 0 := by
    have h2y2 : 2 ∣ y ^ 2 := ⟨u * v, by linarith⟩
    exact Int.emod_eq_zero_of_dvd (Int.Prime.dvd_pow' Nat.prime_two h2y2)
  obtain ⟨y', hy'⟩ := Int.dvd_of_emod_eq_zero hy_even
  have hy'_pos : 0 < y' := by linarith
  have hur_eq : u * (r * s) = y' ^ 2 := by
    apply (mul_right_inj' (by decide : (4 : ℤ) ≠ 0)).mp
    calc
      4 * (u * (r * s)) = 2 * u * (2 * r * s) := by ring
      _ = 2 * u * v := by rw [← hs_eq]
      _ = y ^ 2 := hyv
      _ = (2 * y') ^ 2 := by rw [hy']
      _ = 4 * y' ^ 2 := by ring
  have hur_cop : Int.gcd u (r * s) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    have hcop_uv : IsCoprime u (2 * (r * s)) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [hs_eq, mul_assoc] using hcop
    exact (IsCoprime.mul_right_iff.mp hcop_uv).2
  obtain ⟨i, hi_pos, hi_sq⟩ := sq_of_coprime_pos hu hur_cop hur_eq
  obtain ⟨d, hd_pos, hd_sq⟩ :=
    sq_of_coprime_pos (mul_pos hr_pos hs_pos) (by rw [Int.gcd_comm]; exact hur_cop)
      (by rw [mul_comm]; exact hur_eq)
  obtain ⟨j, hj_pos, rfl⟩ := sq_of_coprime_pos hr_pos hrs_cop hd_sq
  obtain ⟨k, hk_pos, rfl⟩ :=
    sq_of_coprime_pos hs_pos (by rw [Int.gcd_comm]; exact hrs_cop)
      (by rw [mul_comm]; exact hd_sq)
  have hnew : j ^ 4 - k ^ 4 = i ^ 2 := by
    calc
      j ^ 4 - k ^ 4 = (j ^ 2) ^ 2 - (k ^ 2) ^ 2 := by ring
      _ = u := hr_eq.symm
      _ = i ^ 2 := hi_sq
  have hjx : j < x := by
    have hj_le : j ≤ j ^ 2 := by nlinarith
    have hj2_lt : j ^ 2 < (j ^ 2) ^ 2 + (k ^ 2) ^ 2 := by nlinarith [hk_pos]
    linarith
  exact ⟨j, k, i, ⟨hj_pos, hk_pos, hi_pos, hnew⟩, hjx⟩

private lemma descent_odd_even {x y z : ℤ} (h : FermatRight x y z)
    (hcop : IsCoprime x y) (hx : x % 2 = 1) (hy : y % 2 = 0) :
    ∃ j k i : ℤ, FermatRight j k i ∧ j < x := by
  have hz_odd : z % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
    · exfalso
      have hxz : (z ^ 2) % 2 = 0 := by rw [sq_emod_two, hz]
      have hxy : (x ^ 4 - y ^ 4) % 2 = 1 := by
        rw [Int.sub_emod, pow4_emod_two, pow4_emod_two, hx, hy]
        decide
      rw [h.2.2.2] at hxy
      omega
    · exact hz
  have hpt : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
    delta PythagoreanTriple
    linear_combination -h.2.2.2
  have hcop_zy : Int.gcd z (y ^ 2) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    have hxy2 : IsCoprime (x ^ 2) (y ^ 2) := hcop.pow
    have hzy2 : IsCoprime (z ^ 2) (y ^ 2) := by
      rw [← h.2.2.2]
      have hfac : x ^ 4 - y ^ 4 = x ^ 2 * x ^ 2 + (-y ^ 2) * y ^ 2 := by ring
      rw [hfac]
      exact (hxy2.mul_left hxy2).add_mul_right_left (-y ^ 2)
    exact IsCoprime.of_mul_left_left (by simpa [sq] using hzy2)
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos h.1
  obtain ⟨m, n, _, hym, hxm, hmn_cop, hpar, hm_nonneg⟩ :=
    hpt.coprime_classification' hcop_zy hz_odd hx2_pos
  have hm_pos : 0 < m := by
    apply lt_of_le_of_ne hm_nonneg
    rintro rfl
    simp at hym
    have := h.2.1
    omega
  have hn_pos : 0 < n := by
    have : 0 < 2 * m * n := by linarith [sq_pos_of_pos h.2.1]
    nlinarith
  have hpt_mn : PythagoreanTriple m n x := by
    delta PythagoreanTriple
    linear_combination -hxm
  rcases hpar with ⟨_, hn_odd⟩ | ⟨hm_odd, _⟩
  · exact descent_odd_even_step hpt_mn.symm (by rw [Int.gcd_comm]; exact hmn_cop)
      hn_odd h.1 hn_pos hm_pos h.2.1 (by linarith)
  · exact descent_odd_even_step hpt_mn hmn_cop hm_odd h.1 hm_pos hn_pos h.2.1 hym.symm

end Descent

/-- **Fermat's Right Triangle Theorem** (positive integers):
there are no positive integers `x, y, z` with `x^4 - y^4 = z^2`. -/
theorem fermat_right_triangle_pos {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro heq
  obtain ⟨x0, y0, z0, hmin⟩ := FermatRight.exists_minimal ⟨hx, hy, hz, heq⟩
  have hcop : IsCoprime x0 y0 := hmin.coprime
  have hx_odd : x0 % 2 = 1 := hmin.x_odd
  rcases Int.emod_two_eq_zero_or_one y0 with hy_even | hy_odd
  · obtain ⟨j, k, i, hnew, hjx⟩ := descent_odd_even hmin.1 hcop hx_odd hy_even
    have hle := hmin.2 j k i hnew
    omega
  · obtain ⟨p, q, w, hnew, hpx⟩ := descent_odd_odd hmin.1 hcop hx_odd hy_odd
    have hle := hmin.2 p q w hnew
    omega

/-- **Fermat's Right Triangle Theorem** (nonzero `y, z : ℤ`):
`x ^ 4 - y ^ 4 ≠ z ^ 2` for any integers `x, y, z` with `y ≠ 0` and `z ≠ 0`. -/
theorem fermat_right_triangle {x y z : ℤ} (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro heq
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hy4 : 0 < y ^ 4 := by positivity
    have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
    linarith
  apply fermat_right_triangle_pos (abs_pos.mpr hx0) (abs_pos.mpr hy) (abs_pos.mpr hz)
  have h4x : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  have h4y : |y| ^ 4 = y ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [h4x, h4y, sq_abs, heq]

/-- **Fermat's Right Triangle Theorem** over `ℕ`: `x ^ 4 ≠ y ^ 4 + z ^ 2` for `y, z > 0`. -/
theorem fermat_right_triangle_nat {x y z : ℕ} (hy : 0 < y) (hz : 0 < z) :
    x ^ 4 ≠ y ^ 4 + z ^ 2 := by
  intro heq
  apply fermat_right_triangle (x := (x : ℤ)) (y := (y : ℤ)) (z := (z : ℤ))
    (by exact_mod_cast hy.ne') (by exact_mod_cast hz.ne')
  have hz_eq : (x : ℤ) ^ 4 = (y : ℤ) ^ 4 + (z : ℤ) ^ 2 := by exact_mod_cast heq
  linarith

section CongruentNumberOne

private lemma int_of_sq_eq_int {r : ℚ} {m : ℤ} (hr : 0 < r) (h : r ^ 2 = (m : ℚ)) :
    ∃ w : ℤ, 0 < w ∧ r = (w : ℚ) := by
  have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  have hden0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hq : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 * (r.den : ℚ) ^ 2 = (m : ℚ) * (r.den : ℚ) ^ 2 := by
    rw [← hr_eq, h]
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hden0)] at hq
  have hnumZ : r.num ^ 2 = m * (r.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hdvd : r.den ^ 2 ∣ r.num.natAbs ^ 2 := by
    have hZ : (r.den : ℤ) ^ 2 ∣ r.num ^ 2 := ⟨m, by linarith⟩
    rw [← Int.natCast_dvd_natCast]
    simpa [Int.natAbs_sq] using hZ
  have hcop : Nat.Coprime (r.den ^ 2) (r.num.natAbs ^ 2) := r.reduced.symm.pow 2 2
  have hden1 : r.den = 1 := by
    have h1 : r.den ^ 2 ∣ 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop (by simpa using hdvd)
    have h2 : r.den ^ 2 = 1 := Nat.dvd_one.mp h1
    exact (Nat.pow_eq_one.mp h2).resolve_right two_ne_zero
  have hr_int : r = (r.num : ℚ) := by
    conv_lhs => rw [hr_eq, hden1]
    simp
  have hnum_pos : 0 < r.num := by
    rw [hr_int] at hr
    exact_mod_cast hr
  exact ⟨r.num, hnum_pos, hr_int⟩

private lemma p4_add_4q4_ne_sq_odd {p q w : ℤ} (hp : 0 < p) (hq : 0 < q) (hw : 0 < w)
    (hcop : Int.gcd p q = 1) (hp_odd : p % 2 = 1) :
    p ^ 4 + 4 * q ^ 4 ≠ w ^ 2 := by
  intro heq
  have hw_odd : w % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one w with hw0 | hw0
    · exfalso
      have h1 : (w ^ 2) % 2 = 0 := by rw [sq_emod_two, hw0]
      have h2 : (p ^ 4 + 4 * q ^ 4) % 2 = 1 := by
        have hp4 : p ^ 4 % 2 = 1 := by rw [pow4_emod_two, hp_odd]
        omega
      omega
    · exact hw0
  have hu_even : (w + p ^ 2) % 2 = 0 := by
    rw [Int.add_emod, hw_odd, sq_emod_two, hp_odd]
    decide
  have hv_even : (w - p ^ 2) % 2 = 0 := by
    rw [Int.sub_emod, hw_odd, sq_emod_two, hp_odd]
    decide
  obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hu_even
  obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero hv_even
  have hu_pos : 0 < u := by nlinarith
  have hv_pos : 0 < v := by
    have hp4w2 : p ^ 4 < w ^ 2 := by nlinarith [pow_pos hq 4]
    have hp2w : p ^ 2 < w := by nlinarith
    linarith
  have huv_eq : u * v = (q ^ 2) ^ 2 := by
    apply (mul_right_inj' (by decide : (4 : ℤ) ≠ 0)).mp
    calc
      4 * (u * v) = (2 * u) * (2 * v) := by ring
      _ = (w + p ^ 2) * (w - p ^ 2) := by rw [← hu, ← hv]
      _ = w ^ 2 - p ^ 4 := by ring
      _ = 4 * q ^ 4 := by linarith
      _ = 4 * (q ^ 2) ^ 2 := by ring
  have huv_cop : Int.gcd u v = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one, Int.isCoprime_iff_nat_coprime]
    refine Nat.coprime_of_dvd ?_
    intro d hd hdu hdv
    have hdZ : (d : ℤ) ∣ p ^ 2 := by
      have : (d : ℤ) ∣ u - v := dvd_sub (Int.natCast_dvd.mpr hdu) (Int.natCast_dvd.mpr hdv)
      have huv_sub : u - v = p ^ 2 := by linarith
      rwa [huv_sub] at this
    have hdq : (d : ℤ) ∣ q ^ 2 := by
      have hsq : (d : ℤ) ^ 2 ∣ (q ^ 2) ^ 2 := by
        rw [sq, ← huv_eq]
        exact mul_dvd_mul (Int.natCast_dvd.mpr hdu) (Int.natCast_dvd.mpr hdv)
      exact (Int.pow_dvd_pow_iff two_ne_zero).mp hsq
    have hd1 : (d : ℤ) ∣ 1 := by
      have hcop2 : IsCoprime (p ^ 2) (q ^ 2) := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow
      rcases hcop2 with ⟨a, b, hab⟩
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hdZ a) (dvd_mul_of_dvd_right hdq b)
    have : d ∣ 1 := Int.natCast_dvd_natCast.mp hd1
    exact hd.not_dvd_one this
  obtain ⟨u1, hu1_pos, rfl⟩ := sq_of_coprime_pos hu_pos huv_cop huv_eq
  obtain ⟨v1, hv1_pos, rfl⟩ :=
    sq_of_coprime_pos hv_pos (by rw [Int.gcd_comm]; exact huv_cop) (by rw [mul_comm]; exact huv_eq)
  have hu1v1_eq : u1 * v1 = q ^ 2 := by
    have hsq : (u1 * v1) ^ 2 = (q ^ 2) ^ 2 := by linear_combination huv_eq
    nlinarith [mul_pos hu1_pos hv1_pos, sq_pos_of_pos hq]
  have hu1v1_cop : Int.gcd u1 v1 = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    have hsq_cop : IsCoprime (u1 ^ 2) (v1 ^ 2) := Int.isCoprime_iff_gcd_eq_one.mpr huv_cop
    exact IsCoprime.of_mul_left_left (IsCoprime.of_mul_right_left (by simpa [sq] using hsq_cop))
  obtain ⟨a, ha_pos, rfl⟩ := sq_of_coprime_pos hu1_pos hu1v1_cop hu1v1_eq
  obtain ⟨b, hb_pos, rfl⟩ :=
    sq_of_coprime_pos hv1_pos (by rw [Int.gcd_comm]; exact hu1v1_cop)
      (by rw [mul_comm]; exact hu1v1_eq)
  have hdiff : a ^ 4 - b ^ 4 = p ^ 2 := by linarith
  exact fermat_right_triangle_pos ha_pos hb_pos hp hdiff

private lemma p4_add_4q4_ne_sq {p q w : ℤ} (hp : 0 < p) (hq : 0 < q) (hw : 0 < w) :
    p ^ 4 + 4 * q ^ 4 ≠ w ^ 2 := by
  intro heq
  set d : ℤ := (Int.gcd p q : ℤ)
  have hgcd_ne : p.gcd q ≠ 0 := by
    intro h0
    have h0' := Int.gcd_eq_zero_iff.mp h0
    omega
  have hd_pos : 0 < d := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hgcd_ne)
  obtain ⟨p1, hp1⟩ := Int.gcd_dvd_left p q
  obtain ⟨q1, hq1⟩ := Int.gcd_dvd_right p q
  change p = d * p1 at hp1
  change q = d * q1 at hq1
  have hdw : d ^ 2 ∣ w := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← heq, hp1, hq1]
    exact ⟨p1 ^ 4 + 4 * q1 ^ 4, by ring⟩
  obtain ⟨w1, hw1⟩ := hdw
  have hp1_pos : 0 < p1 := pos_of_mul_pos_right (hp1 ▸ hp) hd_pos.le
  have hq1_pos : 0 < q1 := pos_of_mul_pos_right (hq1 ▸ hq) hd_pos.le
  have hw1_pos : 0 < w1 := pos_of_mul_pos_right (hw1 ▸ hw) (sq_nonneg d)
  have heq1 : p1 ^ 4 + 4 * q1 ^ 4 = w1 ^ 2 := by
    apply (mul_right_inj' (pow_ne_zero 4 hd_pos.ne')).mp
    rw [hp1, hq1, hw1] at heq
    linear_combination heq
  have hcop1 : Int.gcd p1 q1 = 1 := by
    have hgcd : Int.gcd (d * p1) (d * q1) = d.natAbs := by
      rw [← hp1, ← hq1]
      exact (Int.natAbs_natCast (p.gcd q)).symm
    rw [Int.gcd_mul_left] at hgcd
    have hd_nat : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd_pos.ne'
    have hmul : d.natAbs * Int.gcd p1 q1 = d.natAbs * 1 := by simpa using hgcd
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hd_nat) hmul
  rcases Int.emod_two_eq_zero_or_one p1 with hp1_even | hp1_odd
  · obtain ⟨p2, hp2⟩ := Int.dvd_of_emod_eq_zero hp1_even
    have hq1_odd : q1 % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one q1 with hq0 | hq0
      · exfalso
        have h2 : (2 : ℤ) ∣ Int.gcd p1 q1 :=
          Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero hp1_even) (Int.dvd_of_emod_eq_zero hq0)
        rw [hcop1] at h2
        omega
      · exact hq0
    have hw1_even : w1 % 2 = 0 := by
      have h2w : 2 ∣ w1 ^ 2 := by
        rw [← heq1, hp2]
        exact ⟨8 * p2 ^ 4 + 2 * q1 ^ 4, by ring⟩
      exact Int.emod_eq_zero_of_dvd (Int.Prime.dvd_pow' Nat.prime_two h2w)
    obtain ⟨w2, hw2⟩ := Int.dvd_of_emod_eq_zero hw1_even
    have hp2_pos : 0 < p2 := by linarith
    have hw2_pos : 0 < w2 := by linarith
    have heq2 : q1 ^ 4 + 4 * p2 ^ 4 = w2 ^ 2 := by
      rw [hp2, hw2] at heq1
      have h4 : 4 * (q1 ^ 4 + 4 * p2 ^ 4) = 4 * w2 ^ 2 := by
        calc
          4 * (q1 ^ 4 + 4 * p2 ^ 4) = (2 * p2) ^ 4 + 4 * q1 ^ 4 := by ring
          _ = (2 * w2) ^ 2 := heq1
          _ = 4 * w2 ^ 2 := by ring
      exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h4
    have hcop2 : Int.gcd q1 p2 = 1 := by
      rw [← Int.isCoprime_iff_gcd_eq_one]
      have hcop1' : IsCoprime q1 (2 * p2) := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm, ← hp2]
        exact hcop1
      exact (IsCoprime.mul_right_iff.mp hcop1').2
    exact p4_add_4q4_ne_sq_odd hq1_pos hp2_pos hw2_pos hcop2 hq1_odd heq2
  · exact p4_add_4q4_ne_sq_odd hp1_pos hq1_pos hw1_pos hcop1 hp1_odd heq1

/-- **`n = 1` is not a congruent number**: there is no rational right triangle
with positive rational sides `(a, b, c)` and area `1`. -/
theorem one_not_congruent_number :
    ¬ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ (1 / 2 : ℚ) * a * b = 1 := by
  rintro ⟨a, b, c, ha, hb, hc, hpyth, harea⟩
  have hab : a * b = 2 := by linarith
  set p : ℤ := a.num
  set q : ℤ := (a.den : ℤ)
  have ha_eq : a = (p : ℚ) / (q : ℚ) := by simpa [p, q] using (Rat.num_div_den a).symm
  have hq_pos : 0 < q := Int.natCast_pos.mpr a.pos
  have hp_pos : 0 < p := by
    have hdiv : 0 < (p : ℚ) / (q : ℚ) := ha_eq ▸ ha
    have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos
    exact_mod_cast (div_pos_iff.mp hdiv).elim (fun h => h.1) (fun h => by linarith)
  have hb_eq : b = 2 * (q : ℚ) / (p : ℚ) := by
    have hba : b = 2 / a := eq_div_of_mul_eq ha.ne' (by linarith)
    rw [hba, ha_eq, div_div_eq_mul_div, mul_comm]
  have hrat : ((p : ℚ) * (q : ℚ) * c) ^ 2 = ((p ^ 4 + 4 * q ^ 4 : ℤ) : ℚ) := by
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    calc
      ((p : ℚ) * (q : ℚ) * c) ^ 2 = (p : ℚ) ^ 2 * (q : ℚ) ^ 2 * c ^ 2 := by ring
      _ = (p : ℚ) ^ 2 * (q : ℚ) ^ 2 * (a ^ 2 + b ^ 2) := by rw [hpyth]
      _ = ((p ^ 4 + 4 * q ^ 4 : ℤ) : ℚ) := by
        rw [ha_eq, hb_eq]
        push_cast
        field_simp [hpQ, hqQ]
        ring
  have hpqc_pos : 0 < (p : ℚ) * (q : ℚ) * c := by
    have hpQ : (0 : ℚ) < p := by exact_mod_cast hp_pos
    have hqQ : (0 : ℚ) < q := by exact_mod_cast hq_pos
    exact mul_pos (mul_pos hpQ hqQ) hc
  obtain ⟨w, hw_pos, hw_eq⟩ := int_of_sq_eq_int hpqc_pos hrat
  rw [hw_eq] at hrat
  have heqZ : p ^ 4 + 4 * q ^ 4 = w ^ 2 := by exact_mod_cast hrat.symm
  exact p4_add_4q4_ne_sq hp_pos hq_pos hw_pos heqZ

/-- Corollary via `CongruentTriangle`: the elliptic curve `y^2 = x^3 - x`
has no rational point `(x, y)` with `y ≠ 0`. -/
theorem curve_n1_no_nonzero_rat_point :
    ¬ ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - x := by
  rintro ⟨x, y, hy, hcurve⟩
  have hcurve1 : y ^ 2 = x ^ 3 - 1 ^ 2 * x := by simpa using hcurve
  obtain ⟨ha, hb, hc⟩ := congruent_triangle_pos 1 x y one_pos hy hcurve1
  obtain ⟨hpyth, harea⟩ := congruent_triangle_of_elliptic 1 x y one_pos hy hcurve1
  exact one_not_congruent_number ⟨_, _, _, ha, hb, hc, hpyth, harea⟩

end CongruentNumberOne

end Bsd389a1
