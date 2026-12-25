import Mathlib.Tactic

/-!
# Darmon–Vonk Real-Quadratic Singular Modulus Isomorphism (`D₂ = 473`)

Proves unconditionally over any field `K` of characteristic `0` that both the
`D₁ = 5` cubic resolvent `f5_473` and the `D₁ = 8` 3-unit cubic resolvent `f8_473`
of `D₂ = 473` embed explicitly into `K[t] / (t^3 - 5 t^2 + 1)` and satisfy the
exact rational Tschirnhausen isomorphism `y8_of_t t = y8_of_y5 (y5_of_t t)`.

Also verifies the exact cubic discriminants `473 * m^2` and the Gross–Zagier
leading-coefficient prime factorizations.
-/

namespace Bsd389a1

section DarmonVonk473

def g473 {K : Type*} [Ring K] (t : K) : K :=
  t ^ 3 - 5 * t ^ 2 + 1

def f5_473 {K : Type*} [Ring K] (y : K) : K :=
  1430447767797625889 * y ^ 3 - 5361476266091653574 * y ^ 2 +
    5753911390401017228 * y - 1349435655933355272

def f8_473 {K : Type*} [Ring K] (y : K) : K :=
  167333285516153741194275 * y ^ 3 - 518256755643150053501010 * y ^ 2 +
    261825240893003506298788 * y + 222039751115409902182632

def y5_of_t {K : Type*} [Field K] (t : K) : K :=
  (2474567816987861058 + 430899702456135680 * t - 168669027886104320 * t ^ 2) /
    1430447767797625889

def y8_of_t {K : Type*} [Field K] (t : K) : K :=
  (46292143914202 - 178170750005248 * t + 38408976059520 * t ^ 2) /
    67238233273965

def y8_of_y5 {K : Type*} [Field K] (y : K) : K :=
  (-601104435277718499141409552585929336036 +
    4512414844411114392504577862689274838196 * y -
    2317515446467837660337329476175227211889 * y ^ 2) /
    386384304141444914554926894503739804000

private lemma g473_pow_red {K : Type*} [CommRing K] (t : K) (ht : g473 t = 0) :
    t ^ 3 = 5 * t ^ 2 - 1 ∧
    t ^ 4 = 25 * t ^ 2 - t - 5 ∧
    t ^ 5 = 124 * t ^ 2 - 5 * t - 25 ∧
    t ^ 6 = 615 * t ^ 2 - 25 * t - 124 := by
  have ht3 : t ^ 3 = 5 * t ^ 2 - 1 := by unfold g473 at ht; linear_combination ht
  have ht4 : t ^ 4 = 25 * t ^ 2 - t - 5 := by linear_combination t * ht3 + 5 * ht3
  have ht5 : t ^ 5 = 124 * t ^ 2 - 5 * t - 25 := by linear_combination t * ht4 + 25 * ht3
  have ht6 : t ^ 6 = 615 * t ^ 2 - 25 * t - 124 := by linear_combination t * ht5 + 124 * ht3
  exact ⟨ht3, ht4, ht5, ht6⟩

theorem f5_473_y5_of_t_eq_zero {K : Type*} [Field K] [CharZero K]
    (t : K) (ht : g473 t = 0) : f5_473 (y5_of_t t) = 0 := by
  obtain ⟨ht3, ht4, ht5, ht6⟩ := g473_pow_red t ht
  unfold f5_473 y5_of_t
  field_simp [show (1430447767797625889 : K) ≠ 0 by norm_num]
  ring_nf
  rw [ht6, ht5, ht4, ht3]
  ring

theorem f8_473_y8_of_t_eq_zero {K : Type*} [Field K] [CharZero K]
    (t : K) (ht : g473 t = 0) : f8_473 (y8_of_t t) = 0 := by
  obtain ⟨ht3, ht4, ht5, ht6⟩ := g473_pow_red t ht
  unfold f8_473 y8_of_t
  field_simp [show (67238233273965 : K) ≠ 0 by norm_num]
  ring_nf
  rw [ht6, ht5, ht4, ht3]
  ring

theorem tschirnhausen_y8_eq_y8_of_y5 {K : Type*} [Field K] [CharZero K]
    (t : K) (ht : g473 t = 0) : y8_of_t t = y8_of_y5 (y5_of_t t) := by
  obtain ⟨ht3, ht4, _, _⟩ := g473_pow_red t ht
  unfold y8_of_t y8_of_y5 y5_of_t
  field_simp [show (67238233273965 : K) ≠ 0 by norm_num,
              show (1430447767797625889 : K) ≠ 0 by norm_num,
              show (386384304141444914554926894503739804000 : K) ≠ 0 by norm_num]
  ring_nf
  rw [ht4, ht3]
  ring

def cubicDisc (a b c d : ℤ) : ℤ :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

theorem disc_g473 : cubicDisc 1 (-5) 0 1 = 473 := by
  norm_num [cubicDisc]

theorem disc_f5_473 :
    cubicDisc 1430447767797625889 (-5361476266091653574)
      5753911390401017228 (-1349435655933355272) =
    473 * 47888764462330428126797922041856000 ^ 2 := by
  norm_num [cubicDisc]

theorem disc_f8_473 :
    cubicDisc 167333285516153741194275 (-518256755643150053501010)
      261825240893003506298788 222039751115409902182632 =
    473 * 2060218044311324706027494765744240639889899520 ^ 2 := by
  norm_num [cubicDisc]

theorem lc_f5_473_factor :
    (1430447767797625889 : ℕ) = 13 ^ 2 * 17 * 43 * 83 * 127 * 167 * 173 * 193 * 197 := by
  norm_num

theorem lc_f8_473_factor :
    (167333285516153741194275 : ℕ) = 3 ^ 2 * 5 ^ 2 * 13 ^ 6 * 37 ^ 2 * 107 * 139 * 157 ^ 2 * 307 := by
  norm_num

def f5m_473 {K : Type*} [Ring K] (y : K) : K :=
  9613939648686369347 * y ^ 3 + 1596346147372948882 * y ^ 2
    - 24557646098788156636 * y - 9256299832841154024

def y5m_of_t {K : Type*} [Field K] (t : K) : K :=
  (1819986592476707706 + 33965536102440857600 * t - 7075359457480294400 * t ^ 2)
    / 9613939648686369347

def y5m_of_y5 {K : Type*} [Field K] (y : K) : K :=
  (3234436586366821057103643 : K) / 780688627558169049104836
    - (13036122982948390862819555 : K) / 780688627558169049104836 * y
    + (1529632912417054742222835 : K) / 183691441778392717436432 * y ^ 2

theorem f5m_473_y5m_of_t_eq_zero {K : Type*} [Field K] [CharZero K]
    (t : K) (ht : g473 t = 0) :
    f5m_473 (y5m_of_t t) = 0 := by
  obtain ⟨ht3, ht4, ht5, ht6⟩ := g473_pow_red t ht
  unfold f5m_473 y5m_of_t
  field_simp [show (9613939648686369347 : K) ≠ 0 by norm_num]
  ring_nf
  rw [ht6, ht5, ht4, ht3]
  ring

theorem tschirnhausen_y5m_eq_y5m_of_y5 {K : Type*} [Field K] [CharZero K]
    (t : K) (ht : g473 t = 0) :
    y5m_of_t t = y5m_of_y5 (y5_of_t t) := by
  obtain ⟨ht3, ht4, _, _⟩ := g473_pow_red t ht
  unfold y5m_of_t y5m_of_y5 y5_of_t
  field_simp [show (9613939648686369347 : K) ≠ 0 by norm_num,
              show (1430447767797625889 : K) ≠ 0 by norm_num,
              show (780688627558169049104836 : K) ≠ 0 by norm_num,
              show (183691441778392717436432 : K) ≠ 0 by norm_num]
  ring_nf
  rw [ht4, ht3]
  ring

theorem threeway_H473_isomorphism {K : Type*} [Field K] [CharZero K]
    (t : K) (ht : g473 t = 0) :
    f5_473 (y5_of_t t) = 0 ∧
    f8_473 (y8_of_t t) = 0 ∧
    f5m_473 (y5m_of_t t) = 0 ∧
    y8_of_t t = y8_of_y5 (y5_of_t t) ∧
    y5m_of_t t = y5m_of_y5 (y5_of_t t) :=
  ⟨f5_473_y5_of_t_eq_zero t ht,
   f8_473_y8_of_t_eq_zero t ht,
   f5m_473_y5m_of_t_eq_zero t ht,
   tschirnhausen_y8_eq_y8_of_y5 t ht,
   tschirnhausen_y5m_eq_y5m_of_y5 t ht⟩

theorem disc_f5m_473 :
    cubicDisc 9613939648686369347 1596346147372948882
      (-24557646098788156636) (-9256299832841154024) =
    473 * 29805657462289978364653662633984000000 ^ 2 := by
  norm_num [cubicDisc]

theorem lc_f5m_473_factor :
    (9613939648686369347 : ℕ) = 13 ^ 2 * 17 ^ 3 * 83 * 127 * 167 * 173 * 193 * 197 := by
  norm_num

def f8m_473 {K : Type*} [Ring K] (y : K) : K :=
  943566155444910058229025 * y ^ 3 - 1503168481610066500888890 * y ^ 2
    - 3339907625661915976188532 * y + 5147477427166461843769608

def y8m_of_t {K : Type*} [Field K] (t : K) : K :=
  (-12864078184570222 + 333850213399997440 * t - 59523533529305088 * t ^ 2)
    / 89494088487647415

def y8m_of_y8 {K : Type*} [Field K] (y : K) : K :=
  (56392332162433529164942800396897 : K) / 11238637753631465720612914061932
    + (406013777205196650056596920079 : K) / 66500815110245359293567538828 * y
    - (1332262845804091279445382220335 : K) / 266003260440981437174270155312 * y ^ 2

theorem f8m_473_y8m_of_t_eq_zero {K : Type*} [Field K] [CharZero K]
    (t : K) (ht : g473 t = 0) :
    f8m_473 (y8m_of_t t) = 0 := by
  obtain ⟨ht3, ht4, ht5, ht6⟩ := g473_pow_red t ht
  unfold f8m_473 y8m_of_t
  field_simp [show (89494088487647415 : K) ≠ 0 by norm_num]
  ring_nf
  rw [ht6, ht5, ht4, ht3]
  ring

theorem tschirnhausen_y8m_eq_y8m_of_y8 {K : Type*} [Field K] [CharZero K]
    (t : K) (ht : g473 t = 0) :
    y8m_of_t t = y8m_of_y8 (y8_of_t t) := by
  obtain ⟨ht3, ht4, _, _⟩ := g473_pow_red t ht
  unfold y8m_of_t y8m_of_y8 y8_of_t
  field_simp [show (89494088487647415 : K) ≠ 0 by norm_num,
              show (67238233273965 : K) ≠ 0 by norm_num,
              show (11238637753631465720612914061932 : K) ≠ 0 by norm_num,
              show (66500815110245359293567538828 : K) ≠ 0 by norm_num,
              show (266003260440981437174270155312 : K) ≠ 0 by norm_num]
  ring_nf
  rw [ht4, ht3]
  ring

theorem fourway_H473_isomorphism {K : Type*} [Field K] [CharZero K]
    (t : K) (ht : g473 t = 0) :
    f5_473 (y5_of_t t) = 0 ∧
    f8_473 (y8_of_t t) = 0 ∧
    f5m_473 (y5m_of_t t) = 0 ∧
    f8m_473 (y8m_of_t t) = 0 ∧
    y8_of_t t = y8_of_y5 (y5_of_t t) ∧
    y5m_of_t t = y5m_of_y5 (y5_of_t t) ∧
    y8m_of_t t = y8m_of_y8 (y8_of_t t) :=
  ⟨f5_473_y5_of_t_eq_zero t ht,
   f8_473_y8_of_t_eq_zero t ht,
   f5m_473_y5m_of_t_eq_zero t ht,
   f8m_473_y8m_of_t_eq_zero t ht,
   tschirnhausen_y8_eq_y8_of_y5 t ht,
   tschirnhausen_y5m_eq_y5m_of_y5 t ht,
   tschirnhausen_y8m_eq_y8m_of_y8 t ht⟩

theorem disc_f8m_473 :
    cubicDisc 943566155444910058229025 (-1503168481610066500888890)
      (-3339907625661915976188532) 5147477427166461843769608 =
    473 * 282435449793597462172226830114112002084432773120 ^ 2 := by
  norm_num [cubicDisc]

theorem lc_f8m_473_factor :
    (943566155444910058229025 : ℕ) = 3 ^ 2 * 5 ^ 2 * 11 ^ 5 * 13 ^ 2 * 37 ^ 2 * 107 * 139 * 157 ^ 2 * 307 := by
  norm_num

end DarmonVonk473

end Bsd389a1
