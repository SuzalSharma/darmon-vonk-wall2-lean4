import Mathlib.Tactic

/-!
# Darmon–Vonk `√10`-Twist & `D₄` Resolvents on `D₂ = 221`

Formalizes the exact algebraic structure and `√10`-quadratic twist relating the two
non-genus degree-4 Darmon–Vonk singular moduli on `D₂ = 221 = 13 · 17`:
- `P5_221` (from `J_{D₁ = 5}`) and `P8_221` (the 3-unit companion from `J_{D₁ = 8}`)
- Quadratic resolvents `q5_221` and `q8_221` in `y = x + 1/x`
- Exact `√10`-twist identity `d8_eq_ten_mul_sq_mul_d5` over `ℚ(√13)`
- Explicit quartic root transfer `P8_221_root_from_P5_221` over `ℚ(√13, √10)`
- Exact quadratic/quartic discriminants and leading-coefficient factorization.
-/

namespace Bsd389a1

section DarmonVonk221

def P5_221 {K : Type*} [Ring K] (x : K) : K :=
  23 * x ^ 4 - 32 * x ^ 3 + 43 * x ^ 2 - 32 * x + 23

def P8_221 {K : Type*} [Ring K] (x : K) : K :=
  987820041 * x ^ 4 + 2135195036 * x ^ 3 + 2904049846 * x ^ 2 + 2135195036 * x + 987820041

def q5_221 {K : Type*} [Ring K] (y : K) : K :=
  23 * y ^ 2 - 32 * y - 3

def q8_221 {K : Type*} [Ring K] (y : K) : K :=
  987820041 * y ^ 2 + 2135195036 * y + 928409764

def y5_221 {K : Type*} [Field K] (s13 : K) : K :=
  (16 + 5 * s13) / 23

def y8_221 {K : Type*} [Field K] (s13 : K) : K :=
  (-1067597518 + 130873600 * s13) / 987820041

def twistScale_221 {K : Type*} [Field K] (s13 : K) : K :=
  (73683104 + 7893160 * s13) / 227958471

def quarticDisc (a b c d e : ℤ) : ℤ :=
  256 * a ^ 3 * e ^ 3 - 192 * a ^ 2 * b * d * e ^ 2 - 128 * a ^ 2 * c ^ 2 * e ^ 2 +
    144 * a ^ 2 * c * d ^ 2 * e - 27 * a ^ 2 * d ^ 4 + 144 * a * b ^ 2 * c * e ^ 2 -
    6 * a * b ^ 2 * d ^ 2 * e - 80 * a * b * c ^ 2 * d * e + 18 * a * b * c * d ^ 3 +
    16 * a * c ^ 4 * e - 4 * a * c ^ 3 * d ^ 2 - 27 * b ^ 4 * e ^ 2 +
    18 * b ^ 3 * c * d * e - 4 * b ^ 3 * d ^ 3 - 4 * b ^ 2 * c ^ 3 * e + b ^ 2 * c ^ 2 * d ^ 2

theorem q5_221_y5_eq_zero {K : Type*} [Field K] [CharZero K]
    (s13 : K) (hs13 : s13 ^ 2 = 13) : q5_221 (y5_221 s13) = 0 := by
  unfold q5_221 y5_221
  field_simp [show (23 : K) ≠ 0 by norm_num]
  linear_combination 25 * hs13

theorem q8_221_y8_eq_zero {K : Type*} [Field K] [CharZero K]
    (s13 : K) (hs13 : s13 ^ 2 = 13) : q8_221 (y8_221 s13) = 0 := by
  unfold q8_221 y8_221
  field_simp [show (987820041 : K) ≠ 0 by norm_num]
  linear_combination 17127899176960000 * hs13

theorem d8_eq_ten_mul_sq_mul_d5 {K : Type*} [Field K] [CharZero K]
    (s13 : K) (hs13 : s13 ^ 2 = 13) :
    (y8_221 s13) ^ 2 - 4 = 10 * (twistScale_221 s13) ^ 2 * ((y5_221 s13) ^ 2 - 4) := by
  unfold y8_221 twistScale_221 y5_221
  field_simp [show (987820041 : K) ≠ 0 by norm_num,
              show (227958471 : K) ≠ 0 by norm_num,
              show (23 : K) ≠ 0 by norm_num]
  have hs13_3 : s13 ^ 3 = 13 * s13 := by linear_combination s13 * hs13
  have hs13_4 : s13 ^ 4 = 169 := by linear_combination (s13 ^ 2 + 13) * hs13
  ring_nf
  rw [hs13_4, hs13_3, hs13]
  ring

theorem P5_221_eq_zero_of_quad {K : Type*} [Field K] [CharZero K]
    (s13 x5 : K) (hs13 : s13 ^ 2 = 13) (hx5 : x5 ^ 2 - y5_221 s13 * x5 + 1 = 0) :
    P5_221 x5 = 0 := by
  have hq : q5_221 (y5_221 s13) = 0 := q5_221_y5_eq_zero s13 hs13
  unfold P5_221
  have hsum : 23 * (x5 ^ 2 + 1) ^ 2 - 32 * x5 * (x5 ^ 2 + 1) - 3 * x5 ^ 2 =
      23 * x5 ^ 4 - 32 * x5 ^ 3 + 43 * x5 ^ 2 - 32 * x5 + 23 := by ring
  rw [← hsum]
  have hx5' : x5 ^ 2 + 1 = y5_221 s13 * x5 := by linear_combination hx5
  rw [hx5']
  unfold q5_221 at hq
  calc 23 * (y5_221 s13 * x5) ^ 2 - 32 * x5 * (y5_221 s13 * x5) - 3 * x5 ^ 2
      = x5 ^ 2 * (23 * (y5_221 s13) ^ 2 - 32 * y5_221 s13 - 3) := by ring
    _ = x5 ^ 2 * 0 := by rw [hq]
    _ = 0 := mul_zero _

theorem P8_221_root_from_P5_221 {K : Type*} [Field K] [CharZero K]
    (s13 s10 x5 : K) (hs13 : s13 ^ 2 = 13) (hs10 : s10 ^ 2 = 10)
    (hx5 : x5 ^ 2 - y5_221 s13 * x5 + 1 = 0) :
    P8_221 (y8_221 s13 / 2 + s10 * twistScale_221 s13 * (x5 - y5_221 s13 / 2)) = 0 := by
  set x8 := y8_221 s13 / 2 + s10 * twistScale_221 s13 * (x5 - y5_221 s13 / 2)
  have hquad8 : x8 ^ 2 - y8_221 s13 * x8 + 1 = 0 := by
    have hd := d8_eq_ten_mul_sq_mul_d5 s13 hs13
    have hdiff5 : (x5 - y5_221 s13 / 2) ^ 2 = ((y5_221 s13) ^ 2 - 4) / 4 := by
      linear_combination hx5
    calc x8 ^ 2 - y8_221 s13 * x8 + 1
        = (x8 - y8_221 s13 / 2) ^ 2 - ((y8_221 s13) ^ 2 - 4) / 4 := by ring
      _ = s10 ^ 2 * (twistScale_221 s13) ^ 2 * (x5 - y5_221 s13 / 2) ^ 2 -
            ((y8_221 s13) ^ 2 - 4) / 4 := by dsimp [x8]; ring
      _ = 10 * (twistScale_221 s13) ^ 2 * (((y5_221 s13) ^ 2 - 4) / 4) -
            ((y8_221 s13) ^ 2 - 4) / 4 := by rw [hs10, hdiff5]
      _ = (10 * (twistScale_221 s13) ^ 2 * ((y5_221 s13) ^ 2 - 4) -
            ((y8_221 s13) ^ 2 - 4)) / 4 := by ring
      _ = 0 := by rw [← hd, sub_self, zero_div]
  have hq : q8_221 (y8_221 s13) = 0 := q8_221_y8_eq_zero s13 hs13
  unfold P8_221
  have hsum : 987820041 * (x8 ^ 2 + 1) ^ 2 + 2135195036 * x8 * (x8 ^ 2 + 1) +
      928409764 * x8 ^ 2 =
      987820041 * x8 ^ 4 + 2135195036 * x8 ^ 3 + 2904049846 * x8 ^ 2 +
        2135195036 * x8 + 987820041 := by ring
  rw [← hsum]
  have hx8' : x8 ^ 2 + 1 = y8_221 s13 * x8 := by linear_combination hquad8
  rw [hx8']
  unfold q8_221 at hq
  calc 987820041 * (y8_221 s13 * x8) ^ 2 + 2135195036 * x8 * (y8_221 s13 * x8) +
        928409764 * x8 ^ 2
      = x8 ^ 2 * (987820041 * (y8_221 s13) ^ 2 + 2135195036 * y8_221 s13 + 928409764) := by ring
    _ = x8 ^ 2 * 0 := by rw [hq]
    _ = 0 := mul_zero _

theorem disc_q5_221 : (-32 : ℤ) ^ 2 - 4 * 23 * (-3) = 13 * 10 ^ 2 := by norm_num

theorem disc_q8_221 :
    (2135195036 : ℤ) ^ 2 - 4 * 987820041 * 928409764 = 13 * 261747200 ^ 2 := by norm_num

theorem disc_P5_221 : quarticDisc 23 (-32) 43 (-32) 23 = 17 * 19500 ^ 2 := by
  norm_num [quarticDisc]

theorem disc_P8_221 :
    quarticDisc 987820041 2135195036 2904049846 2135195036 987820041 =
    17 * 510047900345914884096000000 ^ 2 := by
  norm_num [quarticDisc]

theorem lc_P8_221_factor : (987820041 : ℕ) = 3 * 13 ^ 2 * 107 * 131 * 139 := by norm_num

end DarmonVonk221

end Bsd389a1
