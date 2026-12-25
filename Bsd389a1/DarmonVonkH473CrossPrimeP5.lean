import Mathlib.Tactic
import Bsd389a1.DarmonVonkH473Isomorphism

/-!
# Darmon–Vonk Cross-Prime ($p = 3$ and $p = 5$) Isomorphism for $H_{473}$

Upgrades the 4-way $p = 3$ isomorphism for $H_{473}$ ($t^3 - 5 t^2 + 1 = 0$) from
`Bsd389a1.DarmonVonkH473Isomorphism` to a **6-way cross-prime ($p = 3$ and $p = 5$)
$\mathbb{Q}$-isomorphism** using the two $p = 5$ ($\mathrm{SL}_2(\mathbb{Z}[1/5])$ $U_5$)
singular moduli `f5p_473` and `f5m_473`.

Proves:
1. `f5p_473_y5p_of_t_eq_zero`: `f5p_473 (y5p_of_t t) = 0` when `g473 t = 0`
2. `f5m_473_y5m_of_t_eq_zero`: `f5m_473 (y5m_of_t t) = 0` when `g473 t = 0`
3. `lc_f5p_473_factor` and `lc_f5m_473_factor` (exact factorizations and $p = 5$ Shimura parity shift)
4. `disc_f5p_473` and `disc_f5m_473` (exact cubic discriminants `473 * m^2`)
5. `sixway_H473_cross_prime_isomorphism`: all 6 cocycles vanish simultaneously on
   $\mathbb{Q}[t] / (t^3 - 5 t^2 + 1)$
-/

namespace Bsd389a1

namespace CrossPrimeP5

section DarmonVonk473CrossPrimeP5

def f5p_473 {K : Type*} [Ring K] (y : K) : K :=
  4256827002909 * y ^ 3 + 7757387472042 * y ^ 2 -
    7768528409668 * y - 14792790567176

def f5m_473 {K : Type*} [Ring K] (y : K) : K :=
  8881527944341 * y ^ 3 - 10263963176142 * y ^ 2 -
    17001211361732 * y + 11236044452376

def y5p_of_t {K : Type*} [Field K] (t : K) : K :=
  (-10056182 - 245349280 * t + 44762880 * t ^ 2) / 75640617

def y5m_of_t {K : Type*} [Field K] (t : K) : K :=
  (518510738 + 4868700800 * t - 970303600 * t ^ 2) / 1420362697

private lemma g473_pow_red_p5 {K : Type*} [CommRing K] (t : K) (ht : g473 t = 0) :
    t ^ 3 = 5 * t ^ 2 - 1 ∧
    t ^ 4 = 25 * t ^ 2 - t - 5 ∧
    t ^ 5 = 124 * t ^ 2 - 5 * t - 25 ∧
    t ^ 6 = 615 * t ^ 2 - 25 * t - 124 := by
  have ht3 : t ^ 3 = 5 * t ^ 2 - 1 := by unfold g473 at ht; linear_combination ht
  have ht4 : t ^ 4 = 25 * t ^ 2 - t - 5 := by linear_combination t * ht3 + 5 * ht3
  have ht5 : t ^ 5 = 124 * t ^ 2 - 5 * t - 25 := by linear_combination t * ht4 + 25 * ht3
  have ht6 : t ^ 6 = 615 * t ^ 2 - 25 * t - 124 := by linear_combination t * ht5 + 124 * ht3
  exact ⟨ht3, ht4, ht5, ht6⟩

theorem f5p_473_y5p_of_t_eq_zero {K : Type*} [Field K] [CharZero K]
    (t : K) (ht : g473 t = 0) : f5p_473 (y5p_of_t t) = 0 := by
  obtain ⟨ht3, ht4, ht5, ht6⟩ := g473_pow_red_p5 t ht
  unfold f5p_473 y5p_of_t
  field_simp [show (75640617 : K) ≠ 0 by norm_num]
  ring_nf
  rw [ht6, ht5, ht4, ht3]
  ring

theorem f5m_473_y5m_of_t_eq_zero {K : Type*} [Field K] [CharZero K]
    (t : K) (ht : g473 t = 0) : f5m_473 (y5m_of_t t) = 0 := by
  obtain ⟨ht3, ht4, ht5, ht6⟩ := g473_pow_red_p5 t ht
  unfold f5m_473 y5m_of_t
  field_simp [show (1420362697 : K) ≠ 0 by norm_num]
  ring_nf
  rw [ht6, ht5, ht4, ht3]
  ring

theorem lc_f5p_473_factor :
    (4256827002909 : ℕ) = 3 ^ 4 * 13 ^ 3 * 37 ^ 2 * 101 * 173 ∧
    (75640617 : ℕ) = 3 ^ 2 * 13 * 37 * 101 * 173 := by
  exact ⟨by norm_num, by norm_num⟩

theorem lc_f5m_473_factor :
    (8881527944341 : ℕ) = 13 ^ 5 * 37 ^ 2 * 101 * 173 ∧
    (1420362697 : ℕ) = 13 ^ 3 * 37 * 101 * 173 := by
  exact ⟨by norm_num, by norm_num⟩

theorem disc_f5p_473 :
    cubicDisc 4256827002909 7757387472042
      (-7768528409668) (-14792790567176) =
    473 * 1008611804839798149120000 ^ 2 := by
  norm_num [cubicDisc]

theorem disc_f5m_473 :
    cubicDisc 8881527944341 (-10263963176142)
      (-17001211361732) 11236044452376 =
    473 * 25108259537938253248000000 ^ 2 := by
  norm_num [cubicDisc]

theorem sixway_H473_cross_prime_isomorphism {K : Type*} [Field K] [CharZero K]
    (t : K) (ht : g473 t = 0) :
    Bsd389a1.f5_473 (Bsd389a1.y5_of_t t) = 0 ∧
    Bsd389a1.f8_473 (Bsd389a1.y8_of_t t) = 0 ∧
    Bsd389a1.f5m_473 (Bsd389a1.y5m_of_t t) = 0 ∧
    Bsd389a1.f8m_473 (Bsd389a1.y8m_of_t t) = 0 ∧
    f5p_473 (y5p_of_t t) = 0 ∧
    f5m_473 (y5m_of_t t) = 0 ∧
    Bsd389a1.y8_of_t t = Bsd389a1.y8_of_y5 (Bsd389a1.y5_of_t t) ∧
    Bsd389a1.y5m_of_t t = Bsd389a1.y5m_of_y5 (Bsd389a1.y5_of_t t) ∧
    Bsd389a1.y8m_of_t t = Bsd389a1.y8m_of_y8 (Bsd389a1.y8_of_t t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fourway_H473_isomorphism t ht
  exact ⟨h1, h2, h3, h4,
    f5p_473_y5p_of_t_eq_zero t ht,
    f5m_473_y5m_of_t_eq_zero t ht,
    h5, h6, h7⟩

end DarmonVonk473CrossPrimeP5

end CrossPrimeP5

export CrossPrimeP5 (sixway_H473_cross_prime_isomorphism)

end Bsd389a1
