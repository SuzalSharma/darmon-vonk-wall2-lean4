import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic
import Bsd389a1.WeakMordellWeil

/-!
# The Full Mordell–Weil Theorem for Congruent-Number Curves `E_n`

We complete the proof of the Mordell–Weil Theorem (`AddGroup.FG ((En (n : ℚ)).toAffine.Point)`)
for every nonzero integer `n : ℤ` via Silverman's naive-height descent:

1. **Naive Height & Northcott Finiteness** (`ratHeight`, `pointHeight`, `northcott_en`):
   `H(P) = max |x.num| x.den` (with `H(𝒪) = 1`), and `{ P | H(P) ≤ B }` is finite for all `B`.
2. **Doubling Lower Bound** (`doubling_height_lower_bound`):
   `H(2P) ≥ (1 / (16 * n^6)) * H(P)^4` via explicit polynomial Bézout identities corresponding
   to the resultant of `(x^2 + n^2)^2` and `4 * x * (x^2 - n^2)` (which divides `256 * n^12`).
3. **Translation Upper Bound** (`translation_height_bound`):
   for every fixed `Q`, `H(P + Q) ≤ C_Q * H(P)^2` for all `P`.
4. **Descent** (`mordell_weil`):
   combining `weak_mordell_weil` with strong induction on `pointHeight P` yields finite
   generation `AddGroup.FG ((En (n : ℚ)).toAffine.Point)`.
-/

namespace Bsd389a1

open WeierstrassCurve

section NaiveHeight

/-- Naive multiplicative height `H(q) = max |q.num| q.den` of a rational number `q`. -/
def ratHeight (q : ℚ) : ℕ :=
  max q.num.natAbs q.den

lemma ratHeight_pos (q : ℚ) : 0 < ratHeight q :=
  lt_of_lt_of_le q.pos (le_max_right _ _)

@[simp]
lemma ratHeight_zero : ratHeight 0 = 1 := by
  simp [ratHeight]

@[simp]
lemma ratHeight_neg (q : ℚ) : ratHeight (-q) = ratHeight q := by
  simp [ratHeight, Rat.neg_num, Rat.neg_den]

lemma ratHeight_int {m : ℤ} (hm : m ≠ 0) : ratHeight (m : ℚ) = m.natAbs := by
  simp only [ratHeight, Rat.num_intCast, Rat.den_intCast]
  exact max_eq_left (Int.natAbs_pos.mpr hm)

lemma natAbs_num_le_ratHeight (q : ℚ) : q.num.natAbs ≤ ratHeight q :=
  le_max_left _ _

lemma den_le_ratHeight (q : ℚ) : q.den ≤ ratHeight q :=
  le_max_right _ _

/-- Exact relation between `max |a| |b|` and `ratHeight (a / b)`:
`max |a| |b| = gcd(|a|, |b|) * H(a / b)` whenever `b ≠ 0`. -/
theorem ratHeight_div_eq_gcd_mul {a b : ℤ} (hb : b ≠ 0) :
    max a.natAbs b.natAbs = Nat.gcd a.natAbs b.natAbs * ratHeight ((a : ℚ) / b) := by
  set q : ℚ := (a : ℚ) / b
  have hqb : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmulQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hdiv : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
    field_simp [hqb, hqd] at hdiv
    linarith
  have hmulZ : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hmulQ
  have hmulN : q.num.natAbs * b.natAbs = a.natAbs * q.den := by
    have h1 := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using h1
  have hdvd_b : q.den ∣ b.natAbs := by
    apply q.reduced.symm.dvd_of_dvd_mul_left
    exact ⟨a.natAbs, by rw [hmulN, mul_comm]⟩
  obtain ⟨g, hg⟩ := hdvd_b
  have ha_eq : a.natAbs = q.num.natAbs * g := by
    have hmul' : q.num.natAbs * (q.den * g) = a.natAbs * q.den := by rwa [← hg]
    have hmul'' : q.num.natAbs * g * q.den = a.natAbs * q.den := by
      calc
        q.num.natAbs * g * q.den = q.num.natAbs * (q.den * g) := by ring
        _ = a.natAbs * q.den := hmul'
    exact (Nat.mul_right_cancel q.pos hmul'').symm
  have hgcd : Nat.gcd a.natAbs b.natAbs = g := by
    rw [ha_eq, hg, Nat.gcd_mul_right, q.reduced, one_mul]
  rw [hgcd, hg, ha_eq, ratHeight]
  rcases le_total q.num.natAbs q.den with hle | hle
  · have hmul_le : q.num.natAbs * g ≤ q.den * g := Nat.mul_le_mul_right g hle
    rw [max_eq_right hmul_le, max_eq_right hle, mul_comm]
  · have hmul_le : q.den * g ≤ q.num.natAbs * g := Nat.mul_le_mul_right g hle
    rw [max_eq_left hmul_le, max_eq_left hle, mul_comm]

/-- Upper bound `H(a / b) ≤ max |a| |b|` for any `a, b : ℤ` with `b ≠ 0`. -/
theorem ratHeight_div_le {a b : ℤ} (hb : b ≠ 0) :
    ratHeight ((a : ℚ) / b) ≤ max a.natAbs b.natAbs := by
  have hgcd_pos : 0 < Nat.gcd a.natAbs b.natAbs :=
    Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hb)
  rw [ratHeight_div_eq_gcd_mul hb]
  exact Nat.le_mul_of_pos_left _ hgcd_pos

/-- Naive height `H(P)` of a rational point on `E_n`. -/
def pointHeight {n : ℚ} : (En n).toAffine.Point → ℕ
  | .zero => 1
  | .some x _ _ => ratHeight x

lemma pointHeight_pos {n : ℚ} (P : (En n).toAffine.Point) : 0 < pointHeight P := by
  rcases P with _ | ⟨x, y, _⟩
  · exact one_pos
  · exact ratHeight_pos x

@[simp]
lemma pointHeight_zero (n : ℚ) : pointHeight (0 : (En n).toAffine.Point) = 1 := rfl

@[simp]
lemma pointHeight_neg {n : ℚ} (P : (En n).toAffine.Point) :
    pointHeight (-P) = pointHeight P := by
  rcases P with _ | ⟨x, y, _⟩
  · rfl
  · simp [WeierstrassCurve.Affine.Point.neg_some, pointHeight]

end NaiveHeight

section Northcott

/-- **Northcott finiteness on `ℚ`**: `{ q : ℚ | ratHeight q ≤ B }` is finite for every `B`. -/
theorem finite_ratHeight_le (B : ℕ) : Set.Finite { q : ℚ | ratHeight q ≤ B } := by
  let S : Finset (ℤ × ℕ) := Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.range (B + 1)
  let f : { q : ℚ // ratHeight q ≤ B } → S := fun ⟨q, hq⟩ =>
    ⟨(q.num, q.den), by
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_range.mpr ?_⟩
      · have hnum : |q.num| ≤ (B : ℤ) := by
          rw [Int.abs_eq_natAbs]
          exact_mod_cast le_trans (natAbs_num_le_ratHeight q) hq
        exact abs_le.mp hnum
      · exact Nat.lt_succ_of_le (le_trans (den_le_ratHeight q) hq)⟩
  have hinj : Function.Injective f := by
    rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ heq
    have hp := congrArg Subtype.val heq
    obtain ⟨hnum, hden⟩ := Prod.ext_iff.mp hp
    have hnum' : q₁.num = q₂.num := hnum
    have hden' : q₁.den = q₂.den := hden
    have hq : q₁ = q₂ := by
      rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂, hnum', hden']
    exact Subtype.ext hq
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)

/-- **Northcott finiteness on `E_n(ℚ)`**: `{ P | pointHeight P ≤ B }` is finite for every `B`. -/
theorem northcott_en (n : ℚ) (B : ℕ) :
    Set.Finite { P : (En n).toAffine.Point | pointHeight P ≤ B } := by
  have : Finite { q : ℚ // ratHeight q ≤ B } := (finite_ratHeight_le B).to_subtype
  let f : { P : (En n).toAffine.Point // pointHeight P ≤ B } →
      Option ({ q : ℚ // ratHeight q ≤ B } × Bool) := fun ⟨P, hP⟩ =>
    match P with
    | .zero => none
    | .some x y _ => some (⟨x, hP⟩, decide (0 ≤ y))
  have hinj : Function.Injective f := by
    rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ heq
    rcases P₁ with _ | ⟨x₁, y₁, h₁⟩ <;> rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
    · rfl
    · simp [f] at heq
    · simp [f] at heq
    · simp only [f, Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨hx, hbool⟩ := heq
      obtain rfl : x₁ = x₂ := congrArg Subtype.val hx
      have e1 : y₁ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁ := (En_equation_iff n x₁ y₁).mp h₁.1
      have e2 : y₂ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁ := (En_equation_iff n x₁ y₂).mp h₂.1
      have hy : y₁ = y₂ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e1.trans e2.symm) with rfl | hneg
        · rfl
        · by_cases hy1 : y₁ = 0
          · subst hy1; simp at hneg; subst hneg; rfl
          · have hlt_or_gt : y₁ < 0 ∨ 0 < y₁ := lt_or_gt_of_ne hy1
            rcases hlt_or_gt with hy1_neg | hy1_pos
            · have hy2_pos : 0 < y₂ := by linarith
              have hb1 : decide (0 ≤ y₁) = false := decide_eq_false (not_le_of_gt hy1_neg)
              have hb2 : decide (0 ≤ y₂) = true := decide_eq_true hy2_pos.le
              rw [hb1, hb2] at hbool
              cases hbool
            · have hy2_neg : y₂ < 0 := by linarith
              have hb1 : decide (0 ≤ y₁) = true := decide_eq_true hy1_pos.le
              have hb2 : decide (0 ≤ y₂) = false := decide_eq_false (not_le_of_gt hy2_neg)
              rw [hb1, hb2] at hbool
              cases hbool
      subst hy
      rfl
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)

end Northcott

section DoublingLowerBound

private lemma bezout_double_s (n r s : ℤ) :
    4 * s * (4 * n ^ 2 * s ^ 2 - 3 * r ^ 2) * (r ^ 2 + n ^ 2 * s ^ 2) ^ 2 +
      r * (3 * r ^ 2 + 5 * n ^ 2 * s ^ 2) * (4 * r * s * (r ^ 2 - n ^ 2 * s ^ 2)) =
      16 * n ^ 6 * s ^ 7 := by
  ring

private lemma bezout_double_r (n r s : ℤ) :
    4 * r * (4 * r ^ 2 - 3 * n ^ 2 * s ^ 2) * (r ^ 2 + n ^ 2 * s ^ 2) ^ 2 -
      n ^ 2 * s * (5 * r ^ 2 + 3 * n ^ 2 * s ^ 2) * (4 * r * s * (r ^ 2 - n ^ 2 * s ^ 2)) =
      16 * r ^ 7 := by
  ring

/-- The gcd of the homogenized doubling numerator `(r^2 + n^2 s^2)^2` and denominator
`4 r s (r^2 - n^2 s^2)` divides `16 * n^6` whenever `gcd(r, s) = 1`. -/
theorem gcd_double_dvd {n r s : ℤ} (_hn : n ≠ 0) (hcop : Nat.Coprime r.natAbs s.natAbs) :
    Nat.gcd ((r ^ 2 + n ^ 2 * s ^ 2) ^ 2).natAbs (4 * r * s * (r ^ 2 - n ^ 2 * s ^ 2)).natAbs ∣
      16 * n.natAbs ^ 6 := by
  set A : ℤ := (r ^ 2 + n ^ 2 * s ^ 2) ^ 2
  set B : ℤ := 4 * r * s * (r ^ 2 - n ^ 2 * s ^ 2)
  set g : ℕ := Nat.gcd A.natAbs B.natAbs
  have hgA : (g : ℤ) ∣ A := Int.natCast_dvd.mpr (Nat.gcd_dvd_left A.natAbs B.natAbs)
  have hgB : (g : ℤ) ∣ B := Int.natCast_dvd.mpr (Nat.gcd_dvd_right A.natAbs B.natAbs)
  have hdvd_s : g ∣ 16 * n.natAbs ^ 6 * s.natAbs ^ 7 := by
    have hZ : (g : ℤ) ∣ 16 * n ^ 6 * s ^ 7 := by
      rw [← bezout_double_s n r s]
      exact dvd_add (dvd_mul_of_dvd_right hgA _) (dvd_mul_of_dvd_right hgB _)
    have hN : g ∣ (16 * n ^ 6 * s ^ 7 : ℤ).natAbs := Int.natCast_dvd.mp hZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using hN
  have hdvd_r : g ∣ 16 * r.natAbs ^ 7 := by
    have hZ : (g : ℤ) ∣ 16 * r ^ 7 := by
      rw [← bezout_double_r n r s]
      exact dvd_sub (dvd_mul_of_dvd_right hgA _) (dvd_mul_of_dvd_right hgB _)
    have hN : g ∣ (16 * r ^ 7 : ℤ).natAbs := Int.natCast_dvd.mp hZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using hN
  have hcop7 : Nat.Coprime (r.natAbs ^ 7) (s.natAbs ^ 7) := hcop.pow 7 7
  have hdvd_nr : g ∣ (16 * n.natAbs ^ 6) * r.natAbs ^ 7 :=
    dvd_trans hdvd_r ⟨n.natAbs ^ 6, by ring⟩
  simpa [Nat.gcd_mul_left, hcop7.gcd_eq_one, mul_one] using Nat.dvd_gcd hdvd_nr hdvd_s

/-- Explicit resultant divisibility: the gcd divides `256 * n^12`. -/
theorem gcd_double_dvd_resultant {n r s : ℤ} (hn : n ≠ 0)
    (hcop : Nat.Coprime r.natAbs s.natAbs) :
    Nat.gcd ((r ^ 2 + n ^ 2 * s ^ 2) ^ 2).natAbs (4 * r * s * (r ^ 2 - n ^ 2 * s ^ 2)).natAbs ∣
      256 * n.natAbs ^ 12 :=
  dvd_trans (gcd_double_dvd hn hcop) ⟨16 * n.natAbs ^ 6, by ring⟩

/-- **Doubling height lower bound (in `ℕ`)**:
for every `n : ℤ` (`n ≠ 0`) and every `P : E_n(ℚ)`,
`H(P)^4 ≤ 16 * |n|^6 * H(2P)`. -/
theorem doubling_height_lower_bound_nat {n : ℤ} (hn : n ≠ 0)
    (P : (En (n : ℚ)).toAffine.Point) :
    pointHeight P ^ 4 ≤ 16 * n.natAbs ^ 6 * pointHeight (P + P) := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hn_pos : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
  have hn4_le : n.natAbs ^ 4 ≤ 16 * n.natAbs ^ 6 := by
    have hn2_ge : 1 ≤ 16 * n.natAbs ^ 2 := by
      have : 1 ≤ n.natAbs ^ 2 := Nat.one_le_pow 2 n.natAbs hn_pos
      nlinarith
    calc
      n.natAbs ^ 4 = 1 * n.natAbs ^ 4 := (one_mul _).symm
      _ ≤ (16 * n.natAbs ^ 2) * n.natAbs ^ 4 := Nat.mul_le_mul_right _ hn2_ge
      _ = 16 * n.natAbs ^ 6 := by ring
  rcases P with _ | ⟨x, y, h⟩
  · change pointHeight (0 : (En (n : ℚ)).toAffine.Point) ^ 4 ≤
      16 * n.natAbs ^ 6 * pointHeight (0 + 0 : (En (n : ℚ)).toAffine.Point)
    simp only [add_zero, pointHeight_zero, one_pow, mul_one]
    exact le_trans (Nat.one_le_pow 4 n.natAbs hn_pos) hn4_le
  · have hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := (En_equation_iff (n : ℚ) x y).mp h.1
    by_cases hy0 : y = 0
    · have hy_neg : y = (En (n : ℚ)).toAffine.negY x y := by
        simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, hy0]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy_neg, pointHeight_zero, mul_one]
      have hx_le : ratHeight x ≤ n.natAbs := by
        rw [hy0, zero_pow two_ne_zero] at hcurve
        have hfac : x * (x ^ 2 - (n : ℚ) ^ 2) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with rfl | hsub
        · simpa using hn_pos
        · have hxsq : x ^ 2 = (n : ℚ) ^ 2 := by linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with rfl | rfl
          · rw [ratHeight_int hn]
          · rw [ratHeight_neg, ratHeight_int hn]
      exact le_trans (Nat.pow_le_pow_left hx_le 4) hn4_le
    · have hy_ne : y ≠ (En (n : ℚ)).toAffine.negY x y := by
        intro hy_eq
        apply hy0
        have : y = -y := by simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hy_eq
        linarith
      have hx0 : x ≠ 0 := by
        intro hx0
        rw [hx0, zero_pow three_ne_zero, mul_zero, sub_zero] at hcurve
        exact hy0 (sq_eq_zero_iff.mp hcurve)
      have haddX : (En (n : ℚ)).toAffine.addX x x ((En (n : ℚ)).toAffine.slope x x y y) =
          ((x ^ 2 + (n : ℚ) ^ 2) / (2 * y)) ^ 2 := by
        have hy' : y ≠ -y := by
          intro hneg; exact hy0 (by linarith)
        have hadd1 : (En (n : ℚ)).toAffine.addX x x ((En (n : ℚ)).toAffine.slope x x y y) =
            ((3 * x ^ 2 - (n : ℚ) ^ 2) / (2 * y)) ^ 2 - 2 * x := by
          simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
                WeierstrassCurve.Affine.slope, hy']
          field_simp [hy0]; ring
        rw [hadd1]
        field_simp [hy0]
        rw [hcurve]
        ring
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne]
      change ratHeight x ^ 4 ≤ 16 * n.natAbs ^ 6 *
        ratHeight ((En (n : ℚ)).toAffine.addX x x ((En (n : ℚ)).toAffine.slope x x y y))
      rw [haddX]
      set r : ℤ := x.num
      set s : ℤ := (x.den : ℤ)
      have hs0 : s ≠ 0 := Int.natCast_ne_zero.mpr x.den_nz
      have hr0 : r ≠ 0 := Rat.num_ne_zero.mpr hx0
      set A : ℤ := (r ^ 2 + n ^ 2 * s ^ 2) ^ 2
      set B : ℤ := 4 * r * s * (r ^ 2 - n ^ 2 * s ^ 2)
      have hsub_ne : r ^ 2 - n ^ 2 * s ^ 2 ≠ 0 := by
        intro h0
        have hxsq : x ^ 2 = (n : ℚ) ^ 2 := by
          rw [← Rat.num_div_den x]
          have h0Q : (r : ℚ) ^ 2 - (n : ℚ) ^ 2 * (s : ℚ) ^ 2 = 0 := by exact_mod_cast h0
          have hsQ : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs0
          field_simp [hsQ]
          linear_combination h0Q
        apply hy0
        have hy2 : y ^ 2 = 0 := by
          rw [hcurve, show x ^ 3 - (n : ℚ) ^ 2 * x = x * (x ^ 2 - (n : ℚ) ^ 2) by ring, hxsq]
          ring
        exact sq_eq_zero_iff.mp hy2
      have hB0 : B ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr0) hs0) hsub_ne
      have hdiv_eq : ((x ^ 2 + (n : ℚ) ^ 2) / (2 * y)) ^ 2 = (A : ℚ) / (B : ℚ) := by
        have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0
        have hsQ : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs0
        have hx_eq : x = (r : ℚ) / (s : ℚ) := (Rat.num_div_den x).symm
        calc
          ((x ^ 2 + (n : ℚ) ^ 2) / (2 * y)) ^ 2
              = (x ^ 2 + (n : ℚ) ^ 2) ^ 2 / (4 * y ^ 2) := by ring
          _ = (x ^ 2 + (n : ℚ) ^ 2) ^ 2 / (4 * x * (x ^ 2 - (n : ℚ) ^ 2)) := by
              rw [hcurve]; ring
          _ = (A : ℚ) / (B : ℚ) := by
              rw [hx_eq]
              dsimp only [A, B]
              push_cast
              field_simp [hsQ, hr0, hsub_ne]
      rw [hdiv_eq]
      have hcop : Nat.Coprime r.natAbs s.natAbs := by
        simpa [r, s] using x.reduced
      have hdvd : Nat.gcd A.natAbs B.natAbs ∣ 16 * n.natAbs ^ 6 :=
        gcd_double_dvd hn hcop
      have hle_gcd : Nat.gcd A.natAbs B.natAbs ≤ 16 * n.natAbs ^ 6 :=
        Nat.le_of_dvd (mul_pos (by norm_num) (pow_pos hn_pos 6)) hdvd
      have hrel := ratHeight_div_eq_gcd_mul (a := A) hB0
      have hmax_le : max A.natAbs B.natAbs ≤ 16 * n.natAbs ^ 6 * ratHeight ((A : ℚ) / B) := by
        rw [hrel]
        exact Nat.mul_le_mul_right _ hle_gcd
      have hA_ge : ratHeight x ^ 4 ≤ A.natAbs := by
        have hM_sq : ratHeight x ^ 2 ≤ r.natAbs ^ 2 + n.natAbs ^ 2 * x.den ^ 2 := by
          dsimp only [ratHeight]
          rcases le_total x.num.natAbs x.den with hle | hle
          · rw [max_eq_right hle]
            have hn2_ge : 1 ≤ n.natAbs ^ 2 := Nat.one_le_pow 2 n.natAbs hn_pos
            nlinarith [Nat.le_add_left (n.natAbs ^ 2 * x.den ^ 2) (r.natAbs ^ 2)]
          · rw [max_eq_left hle]
            exact Nat.le_add_right _ _
        have hA_nat : A.natAbs = (r.natAbs ^ 2 + n.natAbs ^ 2 * x.den ^ 2) ^ 2 := by
          dsimp only [A, s]
          have hpos : (0 : ℤ) ≤ r ^ 2 + n ^ 2 * (x.den : ℤ) ^ 2 := by positivity
          rw [Int.natAbs_pow, Int.natAbs_add_of_nonneg (sq_nonneg r) (by positivity)]
          simp [Int.natAbs_mul, Int.natAbs_pow]
        rw [hA_nat, show ratHeight x ^ 4 = (ratHeight x ^ 2) ^ 2 by ring]
        exact Nat.pow_le_pow_left hM_sq 2
      exact le_trans (le_trans hA_ge (le_max_left A.natAbs B.natAbs)) hmax_le

/-- **Doubling height lower bound (in `ℚ`)**:
there exists `c₂ > 0` depending only on `n` such that `c₂ * H(P)^4 ≤ H(2P)` for all `P`. -/
theorem doubling_height_lower_bound {n : ℤ} (hn : n ≠ 0) :
    ∃ c₂ : ℚ, 0 < c₂ ∧
      ∀ P : (En (n : ℚ)).toAffine.Point,
        c₂ * (pointHeight P : ℚ) ^ 4 ≤ (pointHeight (P + P) : ℚ) := by
  have hn_pos : (0 : ℚ) < 16 * (n.natAbs : ℚ) ^ 6 := by
    positivity [Int.natAbs_pos.mpr hn]
  refine ⟨1 / (16 * (n.natAbs : ℚ) ^ 6), one_div_pos.mpr hn_pos, ?_⟩
  intro P
  have hnat : (pointHeight P : ℚ) ^ 4 ≤ (16 * (n.natAbs : ℚ) ^ 6) * (pointHeight (P + P) : ℚ) := by
    exact_mod_cast doubling_height_lower_bound_nat hn P
  rw [one_div_mul_eq_div, div_le_iff₀ hn_pos]
  linarith

end DoublingLowerBound

section TranslationUpperBound

private lemma int_of_sq_eq_int {q : ℚ} {m : ℤ} (h : q ^ 2 = (m : ℚ)) :
    ∃ k : ℤ, q = k := by
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hQ : (q.num : ℚ) ^ 2 = (m : ℚ) * (q.den : ℚ) ^ 2 := by
    have hq := congrArg (fun t : ℚ => t * (q.den : ℚ) ^ 2) h
    rw [← Rat.num_div_den q] at hq
    field_simp [hqd] at hq
    linarith
  have hZ : q.num ^ 2 = m * (q.den : ℤ) ^ 2 := by exact_mod_cast hQ
  have hN : q.num.natAbs ^ 2 = m.natAbs * q.den ^ 2 := by
    have h1 := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hdvd : q.den ∣ q.num.natAbs ^ 2 := by
    refine ⟨m.natAbs * q.den, ?_⟩
    linarith [show m.natAbs * q.den ^ 2 = q.den * (m.natAbs * q.den) by ring]
  have hden1 : q.den = 1 :=
    Nat.eq_one_of_dvd_one ((q.reduced.symm.pow_right 2).dvd_of_dvd_mul_left (by simpa using hdvd))
  refine ⟨q.num, ?_⟩
  rw [← Rat.num_div_den q, hden1]
  simp

private lemma y_scaled_int_and_bound {n : ℤ} {x y : ℚ}
    (hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) :
    ∃ k : ℤ, ((x.den : ℤ) ^ 2 : ℚ) * y = k ∧ k.natAbs ≤ (1 + n.natAbs) * ratHeight x ^ 2 := by
  set r : ℤ := x.num
  set s : ℤ := (x.den : ℤ)
  have hsQ : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr x.den_nz)
  have hsq : ((s ^ 2 : ℤ) * y) ^ 2 = ((r * s * (r ^ 2 - n ^ 2 * s ^ 2) : ℤ) : ℚ) := by
    have hx : x = (r : ℚ) / (s : ℚ) := (Rat.num_div_den x).symm
    calc
      ((s ^ 2 : ℤ) * y) ^ 2 = (s : ℚ) ^ 4 * y ^ 2 := by push_cast; ring
      _ = (s : ℚ) ^ 4 * (x ^ 3 - (n : ℚ) ^ 2 * x) := by rw [hcurve]
      _ = ((r * s * (r ^ 2 - n ^ 2 * s ^ 2) : ℤ) : ℚ) := by
          rw [hx]; push_cast; field_simp [hsQ]
  obtain ⟨k, hk⟩ := int_of_sq_eq_int hsq
  refine ⟨k, by simpa using hk, ?_⟩
  have hk_sq : (k : ℚ) ^ 2 = ((r * s * (r ^ 2 - n ^ 2 * s ^ 2) : ℤ) : ℚ) := by
    rw [← hk, hsq]
  have hk_sqZ : k ^ 2 = r * s * (r ^ 2 - n ^ 2 * s ^ 2) := by exact_mod_cast hk_sq
  have hk_sqN : k.natAbs ^ 2 = r.natAbs * x.den * (r ^ 2 - n ^ 2 * s ^ 2).natAbs := by
    have h1 := congrArg Int.natAbs hk_sqZ
    simpa [Int.natAbs_mul, Int.natAbs_pow, s] using h1
  set M : ℕ := ratHeight x
  have hr_le : r.natAbs ≤ M := natAbs_num_le_ratHeight x
  have hs_le : x.den ≤ M := den_le_ratHeight x
  have hdiff_le : (r ^ 2 - n ^ 2 * s ^ 2).natAbs ≤ (1 + n.natAbs ^ 2) * M ^ 2 := by
    have htri := Int.natAbs_sub_le (r ^ 2) (n ^ 2 * s ^ 2)
    simp only [Int.natAbs_mul, Int.natAbs_pow, s, Int.natAbs_natCast] at htri
    have h1 : r.natAbs ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hr_le 2
    have h2 : n.natAbs ^ 2 * x.den ^ 2 ≤ n.natAbs ^ 2 * M ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs_le 2)
    nlinarith
  have hprod_le : k.natAbs ^ 2 ≤ ((1 + n.natAbs) * M ^ 2) ^ 2 := by
    have h1 : r.natAbs * x.den ≤ M * M := Nat.mul_le_mul hr_le hs_le
    have h2 : 1 + n.natAbs ^ 2 ≤ (1 + n.natAbs) ^ 2 := by
      rw [add_sq]; omega
    calc
      k.natAbs ^ 2 = (r.natAbs * x.den) * (r ^ 2 - n ^ 2 * s ^ 2).natAbs := hk_sqN
      _ ≤ (M * M) * ((1 + n.natAbs ^ 2) * M ^ 2) := Nat.mul_le_mul h1 hdiff_le
      _ = (1 + n.natAbs ^ 2) * M ^ 4 := by ring
      _ ≤ (1 + n.natAbs) ^ 2 * M ^ 4 := Nat.mul_le_mul_right _ h2
      _ = ((1 + n.natAbs) * M ^ 2) ^ 2 := by ring
  by_contra hlt
  exact absurd hprod_le (not_le_of_gt (Nat.pow_lt_pow_left (Nat.lt_of_not_le hlt) two_ne_zero))

/-- **Translation height upper bound**: for any fixed `Q : E_n(ℚ)`, there exists `C_Q > 0`
such that `H(P + Q) ≤ C_Q * H(P)^2` for all `P : E_n(ℚ)`. -/
theorem translation_height_bound {n : ℤ} (_hn : n ≠ 0) (Q : (En (n : ℚ)).toAffine.Point) :
    ∃ C_Q : ℕ, 0 < C_Q ∧
      ∀ P : (En (n : ℚ)).toAffine.Point, pointHeight (P + Q) ≤ C_Q * pointHeight P ^ 2 := by
  rcases Q with _ | ⟨x₀, y₀, hQ⟩
  · refine ⟨1, one_pos, fun P => ?_⟩
    change pointHeight (P + 0) ≤ 1 * pointHeight P ^ 2
    rw [add_zero, one_mul]
    exact Nat.le_self_pow two_ne_zero (pointHeight P)
  · have hcurve0 : y₀ ^ 2 = x₀ ^ 3 - (n : ℚ) ^ 2 * x₀ := (En_equation_iff (n : ℚ) x₀ y₀).mp hQ.1
    obtain ⟨k₀, hk₀, _⟩ := y_scaled_int_and_bound hcurve0
    set r₀ : ℤ := x₀.num
    set s₀ : ℤ := (x₀.den : ℤ)
    set H₀ : ℕ := ratHeight x₀
    set Qpt : (En (n : ℚ)).toAffine.Point := .some x₀ y₀ hQ
    set C_Q : ℕ := pointHeight Qpt + pointHeight (Qpt + Qpt) +
      4 * H₀ ^ 2 + 2 * (1 + n.natAbs ^ 2) * H₀ ^ 2 + 2 * (1 + n.natAbs) * k₀.natAbs + 1
    refine ⟨C_Q, by positivity, fun P => ?_⟩
    rcases P with _ | ⟨x, y, hP⟩
    · change pointHeight (0 + Qpt) ≤ C_Q * pointHeight (0 : (En (n : ℚ)).toAffine.Point) ^ 2
      rw [zero_add, pointHeight_zero, one_pow, mul_one]
      omega
    · have hP_pos : 1 ≤ pointHeight (.some x y hP : (En (n : ℚ)).toAffine.Point) :=
        pointHeight_pos _
      have hP2_pos : 1 ≤ pointHeight (.some x y hP : (En (n : ℚ)).toAffine.Point) ^ 2 :=
        Nat.one_le_pow 2 _ hP_pos
      by_cases hx : x = x₀
      · have hP_eq : (Affine.Point.some x y hP : (En (n : ℚ)).toAffine.Point) =
            .some x₀ y (hx ▸ hP) := by simp [hx]
        have hcurveP : y ^ 2 = x₀ ^ 3 - (n : ℚ) ^ 2 * x₀ := by
          rw [← hx]
          exact (En_equation_iff (n : ℚ) x y).mp hP.1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hcurveP.trans hcurve0.symm) with hy_eq | hneg
        · have hPQ : (Affine.Point.some x y hP : (En (n : ℚ)).toAffine.Point) = Qpt := by
            rw [hP_eq]; simp [Qpt, hy_eq]
          rw [hPQ]
          have h1 : pointHeight (Qpt + Qpt) ≤ C_Q := by omega
          exact le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 _ (pointHeight_pos _)))
        · have hy_eq : y = (En (n : ℚ)).toAffine.negY x₀ y₀ := by
            simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hneg
          rw [hP_eq, WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy_eq, pointHeight_zero]
          exact le_trans (by omega : 1 ≤ C_Q) (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 _ (pointHeight_pos _)))
      · have hcurveP : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := (En_equation_iff (n : ℚ) x y).mp hP.1
        obtain ⟨k, hk, hk_bound⟩ := y_scaled_int_and_bound hcurveP
        set r : ℤ := x.num
        set s : ℤ := (x.den : ℤ)
        set M : ℕ := ratHeight x
        have hsQ : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr x.den_nz)
        have hs0Q : (s₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr x₀.den_nz)
        have hdiff_ne : r * s₀ - r₀ * s ≠ 0 := by
          intro h0
          apply hx
          have h0Q : (r : ℚ) * (s₀ : ℚ) - (r₀ : ℚ) * (s : ℚ) = 0 := by exact_mod_cast h0
          rw [← Rat.num_div_den x, ← Rat.num_div_den x₀]
          change (r : ℚ) / (s : ℚ) = (r₀ : ℚ) / (s₀ : ℚ)
          field_simp [hsQ, hs0Q]
          linarith
        set N : ℤ := (r * s₀ + r₀ * s) * (r * r₀ - n ^ 2 * s * s₀) - 2 * k * k₀
        set D : ℤ := (r * s₀ - r₀ * s) ^ 2
        have hD0 : D ≠ 0 := pow_ne_zero 2 hdiff_ne
        have haddX : (En (n : ℚ)).toAffine.addX x x₀ ((En (n : ℚ)).toAffine.slope x x₀ y y₀) =
            (N : ℚ) / (D : ℚ) := by
          have hslope : (En (n : ℚ)).toAffine.addX x x₀ ((En (n : ℚ)).toAffine.slope x x₀ y y₀) =
              ((y - y₀) / (x - x₀)) ^ 2 - x - x₀ := by
            simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
                  WeierstrassCurve.Affine.slope, hx]
          rw [hslope]
          have hxdiff : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
          have hx_rat : x = (r : ℚ) / (s : ℚ) := (Rat.num_div_den x).symm
          have hx0_rat : x₀ = (r₀ : ℚ) / (s₀ : ℚ) := (Rat.num_div_den x₀).symm
          have hy_rat : y = (k : ℚ) / (s : ℚ) ^ 2 := by
            have hk' : ((s : ℚ) ^ 2) * y = (k : ℚ) := by simpa [s] using hk
            field_simp [hsQ]; linarith
          have hy0_rat : y₀ = (k₀ : ℚ) / (s₀ : ℚ) ^ 2 := by
            have hk0' : ((s₀ : ℚ) ^ 2) * y₀ = (k₀ : ℚ) := by simpa [s₀] using hk₀
            field_simp [hs0Q]; linarith
          have hnum_eq : (y - y₀) ^ 2 - (x + x₀) * (x - x₀) ^ 2 =
              (x + x₀) * (x * x₀ - (n : ℚ) ^ 2) - 2 * y * y₀ := by
            linear_combination hcurveP + hcurve0
          have hcalc : ((y - y₀) / (x - x₀)) ^ 2 - x - x₀ =
              ((x + x₀) * (x * x₀ - (n : ℚ) ^ 2) - 2 * y * y₀) / (x - x₀) ^ 2 := by
            field_simp [hxdiff]
            linear_combination hnum_eq
          rw [hcalc, hx_rat, hx0_rat, hy_rat, hy0_rat]
          dsimp only [N, D]
          push_cast
          have hDQ : ((r : ℚ) * (s₀ : ℚ) - (r₀ : ℚ) * (s : ℚ)) ^ 2 ≠ 0 := by
            exact_mod_cast hD0
          field_simp [hsQ, hs0Q, hDQ]
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
        change ratHeight ((En (n : ℚ)).toAffine.addX x x₀
          ((En (n : ℚ)).toAffine.slope x x₀ y y₀)) ≤ C_Q * M ^ 2
        rw [haddX]
        have hr_le : r.natAbs ≤ M := natAbs_num_le_ratHeight x
        have hs_le : x.den ≤ M := den_le_ratHeight x
        have hr0_le : r₀.natAbs ≤ H₀ := natAbs_num_le_ratHeight x₀
        have hs0_le : x₀.den ≤ H₀ := den_le_ratHeight x₀
        have hlin1 : (r * s₀ + r₀ * s).natAbs ≤ 2 * H₀ * M := by
          have htri := Int.natAbs_add_le (r * s₀) (r₀ * s)
          simp only [Int.natAbs_mul, s, s₀, Int.natAbs_natCast] at htri
          nlinarith
        have hlin2 : (r * r₀ - n ^ 2 * s * s₀).natAbs ≤ (1 + n.natAbs ^ 2) * H₀ * M := by
          have htri := Int.natAbs_sub_le (r * r₀) (n ^ 2 * s * s₀)
          simp only [Int.natAbs_mul, Int.natAbs_pow, s, s₀, Int.natAbs_natCast] at htri
          have hm1 : r.natAbs * r₀.natAbs ≤ M * H₀ := Nat.mul_le_mul hr_le hr0_le
          have hm2 : x.den * x₀.den ≤ M * H₀ := Nat.mul_le_mul hs_le hs0_le
          nlinarith
        have hN_le : N.natAbs ≤ C_Q * M ^ 2 := by
          have htri := Int.natAbs_sub_le ((r * s₀ + r₀ * s) * (r * r₀ - n ^ 2 * s * s₀)) (2 * k * k₀)
          simp only [Int.natAbs_mul] at htri
          have hterm1 : (r * s₀ + r₀ * s).natAbs * (r * r₀ - n ^ 2 * s * s₀).natAbs ≤
              (2 * H₀ * M) * ((1 + n.natAbs ^ 2) * H₀ * M) := Nat.mul_le_mul hlin1 hlin2
          have hterm2 : (2 : ℤ).natAbs * k.natAbs * k₀.natAbs ≤
              2 * ((1 + n.natAbs) * M ^ 2) * k₀.natAbs := by
            have : (2 : ℤ).natAbs = 2 := by norm_num
            rw [this]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk_bound)
          have hsum_le : N.natAbs ≤
              (2 * (1 + n.natAbs ^ 2) * H₀ ^ 2 + 2 * (1 + n.natAbs) * k₀.natAbs) * M ^ 2 := by
            have heq1 : (2 * H₀ * M) * ((1 + n.natAbs ^ 2) * H₀ * M) =
                2 * (1 + n.natAbs ^ 2) * H₀ ^ 2 * M ^ 2 := by ring
            have heq2 : 2 * ((1 + n.natAbs) * M ^ 2) * k₀.natAbs =
                2 * (1 + n.natAbs) * k₀.natAbs * M ^ 2 := by ring
            linarith
          have hC_ge : 2 * (1 + n.natAbs ^ 2) * H₀ ^ 2 + 2 * (1 + n.natAbs) * k₀.natAbs ≤ C_Q := by
            omega
          exact le_trans hsum_le (Nat.mul_le_mul_right _ hC_ge)
        have hD_le : D.natAbs ≤ C_Q * M ^ 2 := by
          have hdiff_le : (r * s₀ - r₀ * s).natAbs ≤ 2 * H₀ * M := by
            have htri := Int.natAbs_sub_le (r * s₀) (r₀ * s)
            simp only [Int.natAbs_mul, s, s₀, Int.natAbs_natCast] at htri
            nlinarith
          have hD_nat : D.natAbs = (r * s₀ - r₀ * s).natAbs ^ 2 := by
            simp only [D, Int.natAbs_pow]
          have hsq_le : D.natAbs ≤ 4 * H₀ ^ 2 * M ^ 2 := by
            rw [hD_nat]
            calc
              (r * s₀ - r₀ * s).natAbs ^ 2 ≤ (2 * H₀ * M) ^ 2 := Nat.pow_le_pow_left hdiff_le 2
              _ = 4 * H₀ ^ 2 * M ^ 2 := by ring
          have hC_ge : 4 * H₀ ^ 2 ≤ C_Q := by omega
          exact le_trans hsq_le (Nat.mul_le_mul_right _ hC_ge)
        exact le_trans (ratHeight_div_le hD0) (max_le hN_le hD_le)

end TranslationUpperBound

section MordellWeilTheorem

private lemma uniform_neg_translation_bound {n : ℤ} (hn : n ≠ 0)
    (T : Finset (En (n : ℚ)).toAffine.Point) :
    ∃ C : ℕ, 0 < C ∧ ∀ Q ∈ T, ∀ P : (En (n : ℚ)).toAffine.Point,
      pointHeight (P + (-Q)) ≤ C * pointHeight P ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert Q T' _ ih =>
      obtain ⟨C', hC'_pos, hC'⟩ := ih
      obtain ⟨CQ, hCQ_pos, hCQ⟩ := translation_height_bound hn (-Q)
      refine ⟨max C' CQ, lt_of_lt_of_le hC'_pos (le_max_left _ _), ?_⟩
      intro Q' hQ' P
      rw [Finset.mem_insert] at hQ'
      rcases hQ' with rfl | hmem
      · exact le_trans (hCQ P) (Nat.mul_le_mul_right _ (le_max_right _ _))
      · exact le_trans (hC' Q' hmem P) (Nat.mul_le_mul_right _ (le_max_left _ _))

/-- **The Mordell–Weil Theorem for congruent-number curves `E_n`**:
for every nonzero integer `n : ℤ`, the rational Mordell–Weil group `E_n(ℚ)`
is finitely generated. -/
theorem mordell_weil (n : ℤ) (hn : n ≠ 0) :
    AddGroup.FG ((En (n : ℚ)).toAffine.Point) := by
  classical
  let E := (En (n : ℚ)).toAffine.Point
  let D : AddSubgroup E := doubleSubgroup (n : ℚ)
  have : Finite (E ⧸ D) := weak_mordell_weil n hn
  let _instF : Fintype (E ⧸ D) := Fintype.ofFinite (E ⧸ D)
  let T : Finset E := (Finset.univ : Finset (E ⧸ D)).image Quotient.out
  obtain ⟨C, _, hC⟩ := uniform_neg_translation_bound hn T
  let K : ℕ := 16 * n.natAbs ^ 6 * C
  let S0 : Set E := { P : E | pointHeight P ≤ K }
  have hS0_fin : S0.Finite := northcott_en (n : ℚ) K
  let S : Set E := (T : Set E) ∪ S0
  have hS_fin : S.Finite := (T.finite_toSet).union hS0_fin
  rw [AddGroup.fg_iff]
  refine ⟨S, ?_, hS_fin⟩
  rw [eq_top_iff]
  intro P _
  have h_gen : ∀ m : ℕ, ∀ P : E, pointHeight P = m → P ∈ AddSubgroup.closure S := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro P hm
      by_cases hle : pointHeight P ≤ K
      · exact AddSubgroup.subset_closure (Or.inr hle)
      · have hK_lt : K < pointHeight P := Nat.lt_of_not_le hle
        let Q : E := Quotient.out (QuotientAddGroup.mk (s := D) P)
        have hQT : Q ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hdiff_mem : -Q + P ∈ D := by
          rw [← QuotientAddGroup.eq]
          exact Quotient.out_eq (QuotientAddGroup.mk (s := D) P)
        obtain ⟨R, hR⟩ := hdiff_mem
        have hR_eq : R + R = P + (-Q) := by
          calc
            R + R = -Q + P := hR.symm
            _ = P + (-Q) := add_comm _ _
        have hdouble : pointHeight R ^ 4 ≤ K * pointHeight P ^ 2 := by
          have h1 : pointHeight R ^ 4 ≤ 16 * n.natAbs ^ 6 * pointHeight (R + R) :=
            doubling_height_lower_bound_nat hn R
          have h2 : pointHeight (R + R) ≤ C * pointHeight P ^ 2 := by
            rw [hR_eq]
            exact hC Q hQT P
          calc
            pointHeight R ^ 4 ≤ 16 * n.natAbs ^ 6 * pointHeight (R + R) := h1
            _ ≤ 16 * n.natAbs ^ 6 * (C * pointHeight P ^ 2) := Nat.mul_le_mul_left _ h2
            _ = K * pointHeight P ^ 2 := by ring
        have hP_pos : 1 ≤ pointHeight P := pointHeight_pos P
        have hP2_pos : 0 < pointHeight P ^ 2 := pow_pos hP_pos 2
        have hK_lt_sq : K < pointHeight P ^ 2 :=
          lt_of_lt_of_le hK_lt (Nat.le_self_pow two_ne_zero (pointHeight P))
        have hpow_lt : pointHeight R ^ 4 < pointHeight P ^ 4 := by
          calc
            pointHeight R ^ 4 ≤ K * pointHeight P ^ 2 := hdouble
            _ < pointHeight P ^ 2 * pointHeight P ^ 2 := Nat.mul_lt_mul_of_pos_right hK_lt_sq hP2_pos
            _ = pointHeight P ^ 4 := by ring
        have hR_lt : pointHeight R < pointHeight P := by
          by_contra hge
          exact not_le_of_gt hpow_lt (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 4)
        have hR_cl : R ∈ AddSubgroup.closure S := ih (pointHeight R) (hm ▸ hR_lt) R rfl
        have hQ_cl : Q ∈ AddSubgroup.closure S := AddSubgroup.subset_closure (Or.inl hQT)
        have hP_eq : P = Q + (R + R) := by
          rw [hR_eq]
          abel
        rw [hP_eq]
        exact AddSubgroup.add_mem _ hQ_cl (AddSubgroup.add_mem _ hR_cl hR_cl)
  exact h_gen (pointHeight P) P rfl

end MordellWeilTheorem

end Bsd389a1
