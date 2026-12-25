import Bsd389a1.ExactRankOneCurves
import Bsd389a1.RankTwoMoreCurves

/-!
# Exact Mordell-Weil Rank 2 for `E_41` and `E_65`

Proves:
- `mwRank_41_eq_two : mwRank 41 = 2` (from `card_range_alphaHom_le` on `{41}`,
  `card_range_alphaDualHom_pos_le` on `{2, 41}`, `two_pow_mwRank_mul_four_le`, and
  `mwRank_41_ge_two` with zero extra obstructions).
- `mwRank_65_eq_two : mwRank 65 = 2` (from primary mod-16 obstruction ruling out
  `d ∈ {5, -5, 13, -13}` so `|im(α_65)| ≤ 4`, and dual mod-5 obstruction ruling out `d = 5`
  so `|im(α'_65)| ≤ 7`, giving `4 * 2 ^ mwRank 65 ≤ 28 < 32`).
-/

namespace Bsd389a1

open WeierstrassCurve

section RankTwoE41

private lemma alphaHom_41_mem_Q_S_2 (P : (En (41 : ℚ)).toAffine.Point) :
    (alphaHom (by norm_num : (41 : ℚ) ≠ 0) P).toMul ∈ Q_S_2 {41} := by
  have hp41 : Nat.Prime 41 := by norm_num
  intro p hp hp41_ne
  rw [Finset.mem_singleton] at hp41_ne
  change padicParity p (QuotientGroup.mk _) = 1
  rw [padicParity_mk_eq_one_iff hp]
  rcases P with _ | ⟨x, y, hns⟩
  · rw [show (Affine.Point.zero : (En (41 : ℚ)).toAffine.Point) = 0 from rfl,
        Units.val_mk0, alpha_zero]
    simp
  · by_cases hx : x = 0
    · subst hx
      rw [Units.val_mk0, alpha_some_zero]
      simp
    · rw [Units.val_mk0, alpha_some_ne_zero hx]
      have hp_ndvd : ¬ (p : ℤ) ∣ 41 := by
        intro hd
        exact hp41_ne ((Nat.prime_dvd_prime_iff_eq hp hp41).mp (Int.natCast_dvd.mp hd))
      exact even_padicValRat_of_En_not_dvd (by norm_num) hp hp_ndvd hx
        ((En_equation_iff 41 x y).mp hns.1)

private lemma alphaDualHom_41_mem_Q_S_2 (Q : (EnDual (41 : ℚ)).toAffine.Point) :
    (alphaDualHom (by norm_num : (41 : ℚ) ≠ 0) Q).toMul ∈ Q_S_2 ({2, 41} : Finset ℕ) := by
  have hp41 : Nat.Prime 41 := by norm_num
  have hmem := alphaDualHom_mem_Q_S_2 (n := 41) (by norm_num) Q
  intro p hp hpT
  apply hmem p hp
  intro hpS
  rw [supportPrimes, Nat.mem_primeFactors] at hpS
  have hdvd : p ∣ 2 * 41 := by simpa using hpS.2.1
  rcases hp.dvd_mul.mp hdvd with h2p | h41p
  · have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2p
    exact hpT (by subst hp2; simp)
  · have hp41' := (Nat.prime_dvd_prime_iff_eq hp hp41).mp h41p
    exact hpT (by subst hp41'; simp)

/-- Exact Mordell-Weil rank of `E_41 : y^2 = x^3 - 1681 x` is `2`. -/
theorem mwRank_41_eq_two : mwRank 41 = 2 := by
  have h1 : Nat.card (Set.range (alphaHom (by norm_num : (41 : ℚ) ≠ 0))) ≤ 4 := by
    simpa using card_range_alphaHom_le (n := 41) (by norm_num) {41} alphaHom_41_mem_Q_S_2
  have h2 : Nat.card (Set.range (alphaDualHom (by norm_num : (41 : ℚ) ≠ 0))) ≤ 4 := by
    have hcard : ({2, 41} : Finset ℕ).card = 2 := by decide
    have hle := card_range_alphaDualHom_pos_le (n := 41) (by norm_num) {2, 41}
      alphaDualHom_41_mem_Q_S_2
    rw [hcard] at hle
    exact hle
  have hbound : 4 * 2 ^ mwRank 41 ≤ 16 := by
    calc 4 * 2 ^ mwRank 41
        ≤ Nat.card (Set.range (alphaHom (by norm_num : (41 : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by norm_num : (41 : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le 41 (by norm_num)
      _ ≤ 4 * 4 := Nat.mul_le_mul h1 h2
      _ = 16 := by norm_num
  have hle : mwRank 41 ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ mwRank 41 := by omega
    have h8 : 8 ≤ 2 ^ mwRank 41 := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ mwRank 41 := Nat.pow_le_pow_right (by norm_num) hge3
    omega
  exact Nat.le_antisymm hle mwRank_41_ge_two

end RankTwoE41

section RankTwoE65

private lemma rat_isInt_of_sq' {z : ℚ} {M : ℤ} (hz : z ^ 2 = (M : ℚ)) :
    ∃ Z : ℤ, z = (Z : ℚ) := by
  have hnum : (z.num : ℚ) / (z.den : ℚ) = z := Rat.num_div_den z
  have hden0 : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_nz
  have hq : (z.num : ℚ) ^ 2 = (M : ℚ) * (z.den : ℚ) ^ 2 := by
    rw [← hnum, div_pow] at hz
    field_simp [hden0] at hz
    linarith
  have hZ : z.num ^ 2 = M * (z.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hdvdZ : (z.den : ℤ) ∣ z.num ^ 2 := ⟨M * z.den, by linarith⟩
  have hdvdN : z.den ∣ z.num.natAbs ^ 2 := by
    rw [← Int.natCast_dvd_natCast]
    simpa [Int.natAbs_sq] using hdvdZ
  have hcop : Nat.Coprime z.den (z.num.natAbs ^ 2) := z.reduced.symm.pow_right 2
  have hden1 : z.den = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (dvd_refl z.den) hdvdN)
  refine ⟨z.num, ?_⟩
  rw [← hnum, hden1]
  simp

lemma primary_sqClass_int_equation {n d c : ℤ} (hd0 : d ≠ 0) (hdc : d * c = -(n ^ 2))
    (hd_dvd : ∀ k : ℤ, d ∣ k ^ 2 → d ∣ k) {x y : ℚ} (_hx : x ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) {r : ℚ} (hr0 : r ≠ 0)
    (ha_eq : x = (d : ℚ) * r ^ 2) :
    ∃ W U V : ℤ, IsCoprime U V ∧ W ^ 2 = d * U ^ 4 + c * V ^ 4 := by
  let p : ℤ := r.num
  let q : ℤ := (r.den : ℤ)
  have hq_pos : 0 < q := Int.natCast_pos.mpr r.pos
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hp0 : p ≠ 0 := Rat.num_ne_zero.mpr hr0
  have hpQ0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
  have hcop : IsCoprime p q :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [p, q, Int.natAbs_natCast] using r.reduced)
  have hr_eq : r = (p : ℚ) / (q : ℚ) := (Rat.num_div_den r).symm
  let z : ℚ := y * (q : ℚ) ^ 3 / (p : ℚ)
  have hz_sq : z ^ 2 = ((d ^ 3 * p ^ 4 - n ^ 2 * d * q ^ 4 : ℤ) : ℚ) := by
    rw [ha_eq, hr_eq] at hcurve
    have hy2 : y ^ 2 = (d : ℚ) ^ 3 * (p : ℚ) ^ 6 / (q : ℚ) ^ 6 -
        (n : ℚ) ^ 2 * (d : ℚ) * (p : ℚ) ^ 2 / (q : ℚ) ^ 2 := by
      linear_combination hcurve
    dsimp only [z]
    rw [div_pow, mul_pow, hy2]
    field_simp [hpQ0, hq0]
    push_cast
    ring
  obtain ⟨Z, hZ⟩ := rat_isInt_of_sq' hz_sq
  have hZ_sq : Z ^ 2 = d ^ 3 * p ^ 4 - n ^ 2 * d * q ^ 4 := by
    have hz_eq : (Z : ℚ) ^ 2 = ((d ^ 3 * p ^ 4 - n ^ 2 * d * q ^ 4 : ℤ) : ℚ) := by
      rw [← hZ]; exact hz_sq
    exact_mod_cast hz_eq
  have hd_dvd_sq : d ∣ Z ^ 2 := ⟨d ^ 2 * p ^ 4 - n ^ 2 * q ^ 4, by linarith⟩
  obtain ⟨W, hW⟩ := hd_dvd Z hd_dvd_sq
  refine ⟨W, p, q, hcop, ?_⟩
  have hmul : d ^ 2 * W ^ 2 = d ^ 2 * (d * p ^ 4 + c * q ^ 4) := by
    calc d ^ 2 * W ^ 2 = Z ^ 2 := by rw [hW]; ring
      _ = d ^ 3 * p ^ 4 + (-(n ^ 2)) * d * q ^ 4 := by rw [hZ_sq]; ring
      _ = d ^ 3 * p ^ 4 + (d * c) * d * q ^ 4 := by rw [hdc]
      _ = d ^ 2 * (d * p ^ 4 + c * q ^ 4) := by ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hd0) hmul

private lemma no_primitive_sol_primary_mod16 {d c W U V : ℤ}
    (hdc : (d % 16 = 5 ∧ c % 16 = 3) ∨ (d % 16 = 11 ∧ c % 16 = 13) ∨
           (d % 16 = 13 ∧ c % 16 = 11) ∨ (d % 16 = 3 ∧ c % 16 = 5))
    (hcop : IsCoprime U V) (heq : W ^ 2 = d * U ^ 4 + c * V ^ 4) : False := by
  have hp2Z : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hno_sq : ∀ w : ZMod 16,
      w ^ 2 ≠ 8 ∧ w ^ 2 ≠ 5 ∧ w ^ 2 ≠ 3 ∧ w ^ 2 ≠ 11 ∧ w ^ 2 ≠ 13 := by decide
  have heven_pow4 : ∀ u : ℤ, (2 : ℤ) ∣ u → (u : ZMod 16) ^ 4 = 0 := by
    rintro u ⟨k, rfl⟩
    have h0 : ∀ x : ZMod 16, (2 * x) ^ 4 = 0 := by decide
    push_cast
    exact h0 (k : ZMod 16)
  have hodd_pow4 : ∀ u : ℤ, ¬ (2 : ℤ) ∣ u → (u : ZMod 16) ^ 4 = 1 := by
    intro u hu
    obtain ⟨k, rfl⟩ : ∃ k, u = 2 * k + 1 := ⟨(u - 1) / 2, by omega⟩
    have h1 : ∀ x : ZMod 16, (2 * x + 1) ^ 4 = 1 := by decide
    push_cast
    exact h1 (k : ZMod 16)
  have hz := congrArg (Int.cast : ℤ → ZMod 16) heq
  push_cast at hz
  have h160 : (16 : ZMod 16) = 0 := by decide
  have hd_mod : ∃ a b : ZMod 16, (d : ZMod 16) = a ∧ (c : ZMod 16) = b ∧
      ((a = 5 ∧ b = 3) ∨ (a = 11 ∧ b = 13) ∨ (a = 13 ∧ b = 11) ∨ (a = 3 ∧ b = 5)) := by
    rcases hdc with ⟨hd5, hc3⟩ | ⟨hd11, hc13⟩ | ⟨hd13, hc11⟩ | ⟨hd3, hc5⟩
    · obtain ⟨kd, rfl⟩ : ∃ kd, d = 16 * kd + 5 := ⟨(d - 5) / 16, by omega⟩
      obtain ⟨kc, rfl⟩ : ∃ kc, c = 16 * kc + 3 := ⟨(c - 3) / 16, by omega⟩
      refine ⟨5, 3, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩ <;> [push_cast; push_cast] <;>
        simp [h160]
    · obtain ⟨kd, rfl⟩ : ∃ kd, d = 16 * kd + 11 := ⟨(d - 11) / 16, by omega⟩
      obtain ⟨kc, rfl⟩ : ∃ kc, c = 16 * kc + 13 := ⟨(c - 13) / 16, by omega⟩
      refine ⟨11, 13, ?_, ?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ <;> [push_cast; push_cast] <;>
        simp [h160]
    · obtain ⟨kd, rfl⟩ : ∃ kd, d = 16 * kd + 13 := ⟨(d - 13) / 16, by omega⟩
      obtain ⟨kc, rfl⟩ : ∃ kc, c = 16 * kc + 11 := ⟨(c - 11) / 16, by omega⟩
      refine ⟨13, 11, ?_, ?_, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ <;> [push_cast; push_cast] <;>
        simp [h160]
    · obtain ⟨kd, rfl⟩ : ∃ kd, d = 16 * kd + 3 := ⟨(d - 3) / 16, by omega⟩
      obtain ⟨kc, rfl⟩ : ∃ kc, c = 16 * kc + 5 := ⟨(c - 5) / 16, by omega⟩
      refine ⟨3, 5, ?_, ?_, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩ <;> [push_cast; push_cast] <;>
        simp [h160]
  rcases hd_mod with ⟨a, b, rfl, rfl, hab⟩
  by_cases hU : (2 : ℤ) ∣ U <;> by_cases hV : (2 : ℤ) ∣ V
  · have hunit : IsUnit (2 : ℤ) := hcop.isUnit_of_dvd' hU hV
    rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h
  · rw [heven_pow4 U hU, hodd_pow4 V hV, mul_zero, zero_add, mul_one] at hz
    have hns := hno_sq (W : ZMod 16)
    rcases hab with ⟨_, hc3⟩ | ⟨_, hc13⟩ | ⟨_, hc11⟩ | ⟨_, hc5⟩
    · rw [hc3] at hz; exact hns.2.2.1 hz
    · rw [hc13] at hz; exact hns.2.2.2.2 hz
    · rw [hc11] at hz; exact hns.2.2.2.1 hz
    · rw [hc5] at hz; exact hns.2.1 hz
  · rw [hodd_pow4 U hU, heven_pow4 V hV, mul_one, mul_zero, add_zero] at hz
    have hns := hno_sq (W : ZMod 16)
    rcases hab with ⟨hd5, _⟩ | ⟨hd11, _⟩ | ⟨hd13, _⟩ | ⟨hd3, _⟩
    · rw [hd5] at hz; exact hns.2.1 hz
    · rw [hd11] at hz; exact hns.2.2.2.1 hz
    · rw [hd13] at hz; exact hns.2.2.2.2 hz
    · rw [hd3] at hz; exact hns.2.2.1 hz
  · rw [hodd_pow4 U hU, hodd_pow4 V hV, mul_one, mul_one] at hz
    have hns := hno_sq (W : ZMod 16)
    rcases hab with ⟨hd5, hc3⟩ | ⟨hd11, hc13⟩ | ⟨hd13, hc11⟩ | ⟨hd3, hc5⟩
    · rw [hd5, hc3] at hz
      have : (5 : ZMod 16) + 3 = 8 := by decide
      rw [this] at hz; exact hns.1 hz
    · rw [hd11, hc13] at hz
      have : (11 : ZMod 16) + 13 = 8 := by decide
      rw [this] at hz; exact hns.1 hz
    · rw [hd13, hc11] at hz
      have : (13 : ZMod 16) + 11 = 8 := by decide
      rw [this] at hz; exact hns.1 hz
    · rw [hd3, hc5] at hz
      have : (3 : ZMod 16) + 5 = 8 := by decide
      rw [this] at hz; exact hns.1 hz

private lemma alpha_65_even_five_iff_thirteen (P : (En (65 : ℚ)).toAffine.Point) :
    Even (padicValRat 5 (alpha 65 P)) ↔ Even (padicValRat 13 (alpha 65 P)) := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp5Z : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp hp5
  have hp13Z : Prime (13 : ℤ) := Nat.prime_iff_prime_int.mp hp13
  have hv5_self : padicValRat 5 (5 : ℚ) = 1 := by
    simpa using padicValRat_prime_self' hp5
  have hv13_self : padicValRat 13 (13 : ℚ) = 1 := by
    simpa using padicValRat_prime_self' hp13
  rcases P with _ | ⟨x, y, hns⟩
  · rw [show (Affine.Point.zero : (En (65 : ℚ)).toAffine.Point) = 0 from rfl, alpha_zero]
    simp
  · by_cases hx : x = 0
    · subst hx; rw [alpha_some_zero]; simp
    · rw [alpha_some_ne_zero hx]
      have hcurve := (En_equation_iff 65 x y).mp hns.1
      have heven_other : ∀ p : ℕ, p.Prime → p ≠ 5 → p ≠ 13 → Even (padicValRat p x) := by
        intro p hp hp5ne hp13ne
        have hp_ndvd : ¬ (p : ℤ) ∣ 65 := by
          intro hd
          have hdN : p ∣ 5 * 13 := by simpa using Int.natCast_dvd.mp hd
          rcases hp.dvd_mul.mp hdN with h5d | h13d
          · exact hp5ne ((Nat.prime_dvd_prime_iff_eq hp hp5).mp h5d)
          · exact hp13ne ((Nat.prime_dvd_prime_iff_eq hp hp13).mp h13d)
        exact even_padicValRat_of_En_not_dvd (by norm_num) hp hp_ndvd hx hcurve
      by_cases hx_pos : 0 < x
      · -- Case x > 0: check whether v5 and v13 have opposite parities -> x = 5 r^2 or x = 13 r^2
        constructor <;> intro hE
        · by_contra h13
          let u : ℚˣ := Units.mk0 ((13 : ℚ)⁻¹ * x) (mul_ne_zero (inv_ne_zero (by norm_num)) hx)
          have hu_pos : 0 < (u : ℚ) := mul_pos (inv_pos.mpr (by norm_num)) hx_pos
          have hu_even : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ)) := by
            intro p hp
            have : Fact p.Prime := ⟨hp⟩
            change Even (padicValRat p ((13 : ℚ)⁻¹ * x))
            rw [padicValRat.mul (inv_ne_zero (by norm_num)) hx, padicValRat.inv]
            by_cases hp13ne : p = 13
            · subst hp13ne; rw [hv13_self]
              rw [Int.not_even_iff_odd] at h13; obtain ⟨k, hk⟩ := h13; exact ⟨k, by omega⟩
            · have hv : padicValRat p (13 : ℚ) = 0 :=
                padicValRat_int_zero_of_not_dvd' hp fun hd =>
                  hp13ne ((Nat.prime_dvd_prime_iff_eq hp hp13).mp (Int.natCast_dvd.mp hd))
              rw [hv, neg_zero, zero_add]
              by_cases hp5ne : p = 5
              · subst hp5ne; exact hE
              · exact heven_other p hp hp5ne hp13ne
          obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hu_pos.le, hu_even⟩
          have hr0 : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact u.ne_zero hr
          have ha_eq : x = 13 * r ^ 2 := by
            have hu_eq : (13 : ℚ)⁻¹ * x = r * r := hr; linarith
          obtain ⟨W, U, V, hcop, heq⟩ :=
            primary_sqClass_int_equation (n := 65) (d := 13) (c := -325)
              (by norm_num) (by norm_num) (fun k hk => hp13Z.dvd_of_dvd_pow hk) hx hcurve hr0 ha_eq
          exact no_primitive_sol_primary_mod16 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hcop heq
        · by_contra h5
          let u : ℚˣ := Units.mk0 ((5 : ℚ)⁻¹ * x) (mul_ne_zero (inv_ne_zero (by norm_num)) hx)
          have hu_pos : 0 < (u : ℚ) := mul_pos (inv_pos.mpr (by norm_num)) hx_pos
          have hu_even : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ)) := by
            intro p hp
            have : Fact p.Prime := ⟨hp⟩
            change Even (padicValRat p ((5 : ℚ)⁻¹ * x))
            rw [padicValRat.mul (inv_ne_zero (by norm_num)) hx, padicValRat.inv]
            by_cases hp5ne : p = 5
            · subst hp5ne; rw [hv5_self]
              rw [Int.not_even_iff_odd] at h5; obtain ⟨k, hk⟩ := h5; exact ⟨k, by omega⟩
            · have hv : padicValRat p (5 : ℚ) = 0 :=
                padicValRat_int_zero_of_not_dvd' hp fun hd =>
                  hp5ne ((Nat.prime_dvd_prime_iff_eq hp hp5).mp (Int.natCast_dvd.mp hd))
              rw [hv, neg_zero, zero_add]
              by_cases hp13ne : p = 13
              · subst hp13ne; exact hE
              · exact heven_other p hp hp5ne hp13ne
          obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hu_pos.le, hu_even⟩
          have hr0 : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact u.ne_zero hr
          have ha_eq : x = 5 * r ^ 2 := by
            have hu_eq : (5 : ℚ)⁻¹ * x = r * r := hr; linarith
          obtain ⟨W, U, V, hcop, heq⟩ :=
            primary_sqClass_int_equation (n := 65) (d := 5) (c := -845)
              (by norm_num) (by norm_num) (fun k hk => hp5Z.dvd_of_dvd_pow hk) hx hcurve hr0 ha_eq
          exact no_primitive_sol_primary_mod16 (Or.inl ⟨rfl, rfl⟩) hcop heq
      · -- Case x < 0: opposite parities give x = -5 r^2 or x = -13 r^2
        have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp hx_pos) hx
        constructor <;> intro hE
        · by_contra h13
          let u : ℚˣ := Units.mk0 ((-13 : ℚ)⁻¹ * x) (mul_ne_zero (inv_ne_zero (by norm_num)) hx)
          have hu_pos : 0 < (u : ℚ) := mul_pos_of_neg_of_neg (inv_lt_zero.mpr (by norm_num)) hx_neg
          have hu_even : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ)) := by
            intro p hp
            have : Fact p.Prime := ⟨hp⟩
            change Even (padicValRat p ((-13 : ℚ)⁻¹ * x))
            rw [padicValRat.mul (inv_ne_zero (by norm_num)) hx, padicValRat.inv,
                show (-13 : ℚ) = -(13 : ℚ) by norm_num, padicValRat.neg]
            by_cases hp13ne : p = 13
            · subst hp13ne; rw [hv13_self]
              rw [Int.not_even_iff_odd] at h13; obtain ⟨k, hk⟩ := h13; exact ⟨k, by omega⟩
            · have hv : padicValRat p (13 : ℚ) = 0 :=
                padicValRat_int_zero_of_not_dvd' hp fun hd =>
                  hp13ne ((Nat.prime_dvd_prime_iff_eq hp hp13).mp (Int.natCast_dvd.mp hd))
              rw [hv, neg_zero, zero_add]
              by_cases hp5ne : p = 5
              · subst hp5ne; exact hE
              · exact heven_other p hp hp5ne hp13ne
          obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hu_pos.le, hu_even⟩
          have hr0 : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact u.ne_zero hr
          have ha_eq : x = (-13 : ℤ) * r ^ 2 := by
            have hu_eq : (-13 : ℚ)⁻¹ * x = r * r := hr; push_cast; linarith
          obtain ⟨W, U, V, hcop, heq⟩ :=
            primary_sqClass_int_equation (n := 65) (d := -13) (c := 325)
              (by norm_num) (by norm_num)
              (fun k hk => neg_dvd.mpr (hp13Z.dvd_of_dvd_pow (neg_dvd.mp hk)))
              hx hcurve hr0 ha_eq
          exact no_primitive_sol_primary_mod16 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hcop heq
        · by_contra h5
          let u : ℚˣ := Units.mk0 ((-5 : ℚ)⁻¹ * x) (mul_ne_zero (inv_ne_zero (by norm_num)) hx)
          have hu_pos : 0 < (u : ℚ) := mul_pos_of_neg_of_neg (inv_lt_zero.mpr (by norm_num)) hx_neg
          have hu_even : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ)) := by
            intro p hp
            have : Fact p.Prime := ⟨hp⟩
            change Even (padicValRat p ((-5 : ℚ)⁻¹ * x))
            rw [padicValRat.mul (inv_ne_zero (by norm_num)) hx, padicValRat.inv,
                show (-5 : ℚ) = -(5 : ℚ) by norm_num, padicValRat.neg]
            by_cases hp5ne : p = 5
            · subst hp5ne; rw [hv5_self]
              rw [Int.not_even_iff_odd] at h5; obtain ⟨k, hk⟩ := h5; exact ⟨k, by omega⟩
            · have hv : padicValRat p (5 : ℚ) = 0 :=
                padicValRat_int_zero_of_not_dvd' hp fun hd =>
                  hp5ne ((Nat.prime_dvd_prime_iff_eq hp hp5).mp (Int.natCast_dvd.mp hd))
              rw [hv, neg_zero, zero_add]
              by_cases hp13ne : p = 13
              · subst hp13ne; exact hE
              · exact heven_other p hp hp5ne hp13ne
          obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hu_pos.le, hu_even⟩
          have hr0 : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact u.ne_zero hr
          have ha_eq : x = (-5 : ℤ) * r ^ 2 := by
            have hu_eq : (-5 : ℚ)⁻¹ * x = r * r := hr; push_cast; linarith
          obtain ⟨W, U, V, hcop, heq⟩ :=
            primary_sqClass_int_equation (n := 65) (d := -5) (c := 845)
              (by norm_num) (by norm_num)
              (fun k hk => neg_dvd.mpr (hp5Z.dvd_of_dvd_pow (neg_dvd.mp hk)))
              hx hcurve hr0 ha_eq
          exact no_primitive_sol_primary_mod16 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hcop heq

private lemma card_range_alphaHom_65_le_four :
    Nat.card (Set.range (alphaHom (by norm_num : (65 : ℚ) ≠ 0))) ≤ 4 := by
  let hnQ : (65 : ℚ) ≠ 0 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  let u : Set.range (alphaHom hnQ) → ℚˣ :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose
  have hu : ∀ y, QuotientGroup.mk (u y) = y.1.toMul :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose_spec
  have h5_iff_13 : ∀ y : Set.range (alphaHom hnQ),
      padicParity 5 (QuotientGroup.mk (u y)) = padicParity 13 (QuotientGroup.mk (u y)) := by
    intro y
    obtain ⟨P, hP⟩ := y.2
    have hmk : (QuotientGroup.mk (u y) : SqClass) =
        QuotientGroup.mk (Units.mk0 (alpha 65 P) (alpha_ne_zero 65 P)) := by
      rw [hu y, ← hP]; rfl
    have hev : Even (padicValRat 5 (u y : ℚ)) ↔ Even (padicValRat 13 (u y : ℚ)) := by
      have hpar5 : padicParity 5 (QuotientGroup.mk (u y)) =
          padicParity 5 (QuotientGroup.mk (Units.mk0 (alpha 65 P) (alpha_ne_zero 65 P))) :=
        congrArg (padicParity 5) hmk
      have hpar13 : padicParity 13 (QuotientGroup.mk (u y)) =
          padicParity 13 (QuotientGroup.mk (Units.mk0 (alpha 65 P) (alpha_ne_zero 65 P))) :=
        congrArg (padicParity 13) hmk
      have h5' : Even (padicValRat 5 (u y : ℚ)) ↔ Even (padicValRat 5 (alpha 65 P)) := by
        rw [← padicParity_mk_eq_one_iff hp5,
            ← Units.val_mk0 (alpha_ne_zero 65 P),
            ← padicParity_mk_eq_one_iff hp5]
        rw [hpar5]
      have h13' : Even (padicValRat 13 (u y : ℚ)) ↔ Even (padicValRat 13 (alpha 65 P)) := by
        rw [← padicParity_mk_eq_one_iff hp13,
            ← Units.val_mk0 (alpha_ne_zero 65 P),
            ← padicParity_mk_eq_one_iff hp13]
        rw [hpar13]
      exact h5'.trans ((alpha_65_even_five_iff_thirteen P).trans h13'.symm)
    have hb5 : padicParity 5 (QuotientGroup.mk (u y)) = 1 ↔
        padicParity 13 (QuotientGroup.mk (u y)) = 1 := by
      rw [padicParity_mk_eq_one_iff hp5, padicParity_mk_eq_one_iff hp13]
      exact hev
    have hcardM : ∀ x y : Multiplicative (ZMod 2), (x = 1 ↔ y = 1) → x = y := by
      intro x y hxy
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x.toAdd with hx0 | hx1 <;>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) y.toAdd with hy0 | hy1
      · rw [← ofAdd_toAdd x, ← ofAdd_toAdd y, hx0, hy0]
      · exfalso
        have hx' : x = 1 := by rw [← ofAdd_toAdd x, hx0]; rfl
        have hy' := hxy.mp hx'
        have hy0' : y.toAdd = 0 := by rw [hy']; rfl
        rw [hy1] at hy0'; exact (by decide : (1 : ZMod 2) ≠ 0) hy0'
      · exfalso
        have hy' : y = 1 := by rw [← ofAdd_toAdd y, hy0]; rfl
        have hx' := hxy.mpr hy'
        have hx0' : x.toAdd = 0 := by rw [hx']; rfl
        rw [hx1] at hx0'; exact (by decide : (1 : ZMod 2) ≠ 0) hx0'
      · rw [← ofAdd_toAdd x, ← ofAdd_toAdd y, hx1, hy1]
    exact hcardM _ _ hb5
  let f : Set.range (alphaHom hnQ) → Bool × Multiplicative (ZMod 2) :=
    fun y => (decide (0 < (u y : ℚ)), padicParity 5 (QuotientGroup.mk (u y)))
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    have hsgn : decide (0 < (u y₁ : ℚ)) = decide (0 < (u y₂ : ℚ)) := congrArg Prod.fst h
    have hpar5 : padicParity 5 (QuotientGroup.mk (u y₁)) =
        padicParity 5 (QuotientGroup.mk (u y₂)) := congrArg Prod.snd h
    let v : ℚˣ := (u y₁)⁻¹ * u y₂
    have hv_pos : 0 < (v : ℚ) := by
      rw [show (v : ℚ) = (u y₁ : ℚ)⁻¹ * (u y₂ : ℚ) by simp [v]]
      by_cases h1 : 0 < (u y₁ : ℚ)
      · have h2 : 0 < (u y₂ : ℚ) := by have hs' := hsgn; simp [h1] at hs'; exact hs'
        exact mul_pos (inv_pos.mpr h1) h2
      · have h1' : (u y₁ : ℚ) < 0 := lt_of_le_of_ne (not_lt.mp h1) (u y₁).ne_zero
        have h2 : ¬ 0 < (u y₂ : ℚ) := by have hs' := hsgn; simp [h1] at hs'; exact not_lt.mpr hs'
        have h2' : (u y₂ : ℚ) < 0 := lt_of_le_of_ne (not_lt.mp h2) (u y₂).ne_zero
        exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr h1') h2'
    have hv_even : ∀ p : ℕ, p.Prime → Even (padicValRat p (v : ℚ)) := by
      intro p hp
      rw [← padicParity_mk_eq_one_iff hp]
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          map_mul, map_inv]
      by_cases hp5ne : p = 5
      · subst hp5ne; rw [hpar5, inv_mul_cancel]
      · by_cases hp13ne : p = 13
        · subst hp13ne; rw [← h5_iff_13 y₁, ← h5_iff_13 y₂, hpar5, inv_mul_cancel]
        · obtain ⟨P₁, hP₁⟩ := y₁.2
          obtain ⟨P₂, hP₂⟩ := y₂.2
          have hmem : ∀ P : (En (65 : ℚ)).toAffine.Point,
              (alphaHom hnQ P).toMul ∈ Q_S_2 ({5, 13} : Finset ℕ) := by
            intro P q hq hqT
            have hq_ndvd : ¬ (q : ℤ) ∣ 65 := by
              intro hd
              rcases hq.dvd_mul.mp (show q ∣ 5 * 13 by simpa using Int.natCast_dvd.mp hd) with
                h5d | h13d
              · exact hqT (by rw [(Nat.prime_dvd_prime_iff_eq hq hp5).mp h5d]; simp)
              · exact hqT (by rw [(Nat.prime_dvd_prime_iff_eq hq hp13).mp h13d]; simp)
            change padicParity q (QuotientGroup.mk _) = 1
            rw [padicParity_mk_eq_one_iff hq]
            rcases P with _ | ⟨x, y, hns⟩
            · rw [show (Affine.Point.zero : (En (65 : ℚ)).toAffine.Point) = 0 from rfl,
                  Units.val_mk0, alpha_zero]; simp
            · by_cases hx : x = 0
              · subst hx; rw [Units.val_mk0, alpha_some_zero]; simp
              · rw [Units.val_mk0, alpha_some_ne_zero hx]
                exact even_padicValRat_of_En_not_dvd (by norm_num) hq hq_ndvd hx
                  ((En_equation_iff 65 x y).mp hns.1)
          have hpT : p ∉ ({5, 13} : Finset ℕ) := by simp [hp5ne, hp13ne]
          have hq₁ : QuotientGroup.mk (u y₁) ∈ Q_S_2 ({5, 13} : Finset ℕ) := by
            rw [hu y₁, ← hP₁]; exact hmem P₁
          have hq₂ : QuotientGroup.mk (u y₂) ∈ Q_S_2 ({5, 13} : Finset ℕ) := by
            rw [hu y₂, ← hP₂]; exact hmem P₂
          rw [hq₁ p hp hpT, hq₂ p hp hpT, inv_one, one_mul]
    have hv1 : QuotientGroup.mk v = (1 : SqClass) := sqClass_eq_one_of_pos_even' hv_pos hv_even
    have heq : (QuotientGroup.mk (u y₁) : SqClass) = QuotientGroup.mk (u y₂) := by
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hv1
      exact inv_mul_eq_one.mp hv1
    exact Subtype.ext (Additive.toMul.injective (by rw [← hu y₁, ← hu y₂, heq]))
  have hle := Nat.card_le_card_of_injective f hf
  have hcardM : Fintype.card (Multiplicative (ZMod 2)) = 2 :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card 2)
  have hcard : Nat.card (Bool × Multiplicative (ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, hcardM]
  exact hle.trans_eq hcard

private lemma no_primitive_sol_n65_dual_d5 {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = 5 * U ^ 4 + 3380 * V ^ 4) : False := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp5Z : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp hp5
  have h5W : (5 : ℤ) ∣ W ^ 2 := ⟨U ^ 4 + 676 * V ^ 4, by linarith⟩
  obtain ⟨W₁, rfl⟩ := hp5Z.dvd_of_dvd_pow h5W
  have heq1 : 5 * W₁ ^ 2 = U ^ 4 + 676 * V ^ 4 := by linarith
  have hz := congrArg (Int.cast : ℤ → ZMod 5) heq1
  push_cast at hz
  have h50 : (5 : ZMod 5) = 0 := by decide
  have h676 : (676 : ZMod 5) = 1 := by decide
  simp only [h50, zero_mul, h676, one_mul] at hz
  have hUV : (U : ZMod 5) = 0 ∧ (V : ZMod 5) = 0 :=
    (by decide : ∀ u v : ZMod 5, 0 = u ^ 4 + v ^ 4 → u = 0 ∧ v = 0) _ _ hz
  have h5U : (5 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 5).mp hUV.1
  have h5V : (5 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 5).mp hUV.2
  have hunit : IsUnit (5 : ℤ) := hcop.isUnit_of_dvd' h5U h5V
  rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h

private lemma alphaDual_65_not_d5 (Q : (EnDual (65 : ℚ)).toAffine.Point)
    (h2 : Even (padicValRat 2 (alphaDual 65 Q)))
    (h5 : ¬ Even (padicValRat 5 (alphaDual 65 Q)))
    (h13 : Even (padicValRat 13 (alphaDual 65 Q))) : False := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp5Z : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp hp5
  have hv5_self : padicValRat 5 (5 : ℚ) = 1 := by
    simpa using padicValRat_prime_self' hp5
  have hpos : 0 < alphaDual 65 Q := alphaDual_pos 65 (by norm_num) Q
  let u : ℚˣ := Units.mk0 ((5 : ℚ)⁻¹ * alphaDual 65 Q)
    (mul_ne_zero (inv_ne_zero (by norm_num)) (alphaDual_ne_zero 65 Q))
  have hu_pos : 0 < (u : ℚ) := mul_pos (inv_pos.mpr (by norm_num)) hpos
  have hu_all : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ)) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    change Even (padicValRat p ((5 : ℚ)⁻¹ * alphaDual 65 Q))
    rw [padicValRat.mul (inv_ne_zero (by norm_num)) (alphaDual_ne_zero 65 Q), padicValRat.inv]
    by_cases hp5ne : p = 5
    · subst hp5ne
      rw [hv5_self]
      rw [Int.not_even_iff_odd] at h5
      obtain ⟨k, hk⟩ := h5
      exact ⟨k, by omega⟩
    · have hv5 : padicValRat p (5 : ℚ) = 0 :=
        padicValRat_int_zero_of_not_dvd' hp fun hd =>
          hp5ne ((Nat.prime_dvd_prime_iff_eq hp hp5).mp (Int.natCast_dvd.mp hd))
      rw [hv5, neg_zero, zero_add]
      by_cases hp2 : p = 2
      · subst hp2; exact h2
      · by_cases hp13ne : p = 13
        · subst hp13ne; exact h13
        · have hp_ndvd : ¬ (p : ℤ) ∣ 2 * 65 := by
            intro hd
            have hdN : p ∣ 2 * 5 * 13 := by simpa using Int.natCast_dvd.mp hd
            rcases hp.dvd_mul.mp hdN with h25 | h13d
            · rcases hp.dvd_mul.mp h25 with h2d | h5d
              · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)
              · exact hp5ne ((Nat.prime_dvd_prime_iff_eq hp hp5).mp h5d)
            · exact hp13ne ((Nat.prime_dvd_prime_iff_eq hp hp13).mp h13d)
          rcases Q with _ | ⟨X, Y, hns⟩
          · rw [show (Affine.Point.zero : (EnDual (65 : ℚ)).toAffine.Point) = 0 from rfl,
                alphaDual_zero]; simp
          · by_cases hX : X = 0
            · subst hX; rw [alphaDual_some_zero]; simp
            · rw [alphaDual_some_ne_zero hX]
              exact even_padicValRat_of_dual_curve (by norm_num) hp hp_ndvd hX
                ((EnDual_equation_iff 65 X Y).mp hns.1)
  obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hu_pos.le, hu_all⟩
  have hr0 : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact u.ne_zero hr
  have ha_eq : alphaDual 65 Q = 5 * r ^ 2 := by
    have hu_eq : (5 : ℚ)⁻¹ * alphaDual 65 Q = r * r := hr; linarith
  have hnot5 : ∀ r0 : ℚ, r0 ≠ 0 → 1 = 5 * r0 ^ 2 → False := by
    intro r0 hr0_ne heq_1
    have hlt := congrArg (padicValRat 5) heq_1.symm
    have : Fact (Nat.Prime 5) := ⟨hp5⟩
    rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hr0_ne), hv5_self,
        padicValRat.pow, padicValRat.one] at hlt
    push_cast at hlt; omega
  rcases Q with _ | ⟨X, Y, hns⟩
  · rw [show (Affine.Point.zero : (EnDual (65 : ℚ)).toAffine.Point) = 0 from rfl,
        alphaDual_zero] at ha_eq
    exact hnot5 r hr0 ha_eq
  · by_cases hX : X = 0
    · subst hX; rw [alphaDual_some_zero] at ha_eq
      exact hnot5 r hr0 ha_eq
    · rw [alphaDual_some_ne_zero hX] at ha_eq
      obtain ⟨W, U, V, hcop, heq⟩ :=
        dual_sqClass_int_equation' (n := 65) (d := 5) (c := 3380)
          (by norm_num) (by norm_num) (fun k hk => hp5Z.dvd_of_dvd_pow hk)
          hX ((EnDual_equation_iff 65 X Y).mp hns.1) hr0 ha_eq
      exact no_primitive_sol_n65_dual_d5 hcop heq

private lemma card_range_alphaDualHom_65_le_seven :
    Nat.card (Set.range (alphaDualHom (by norm_num : (65 : ℚ) ≠ 0))) ≤ 7 := by
  let hnQ : (65 : ℚ) ≠ 0 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  let u : Set.range (alphaDualHom hnQ) → ℚˣ :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose
  have hu : ∀ y, QuotientGroup.mk (u y) = y.1.toMul :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose_spec
  have hu_pos : ∀ y, 0 < (u y : ℚ) := by
    intro y
    obtain ⟨Q, hQ⟩ := y.2
    have hmk : (QuotientGroup.mk (u y) : SqClass) =
        QuotientGroup.mk (Units.mk0 (alphaDual (65 : ℚ) Q) (alphaDual_ne_zero (65 : ℚ) Q)) := by
      rw [hu y, ← hQ]; rfl
    obtain ⟨c, hc, hcu⟩ := quotient_mk_eq_iff_sqEquiv.mp hmk
    rw [Units.val_mk0] at hcu
    rw [hcu]
    exact mul_pos (alphaDual_pos (65 : ℚ) hnQ Q) (sq_pos_of_ne_zero hc)
  let T : Type := { x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) //
      x ≠ (1, Multiplicative.ofAdd 1, 1) }
  have hne_d5 : ∀ y : Set.range (alphaDualHom hnQ),
      (padicParity 2 (QuotientGroup.mk (u y)),
       padicParity 5 (QuotientGroup.mk (u y)),
       padicParity 13 (QuotientGroup.mk (u y))) ≠ (1, Multiplicative.ofAdd 1, 1) := by
    intro y heq
    obtain ⟨Q, hQ⟩ := y.2
    have hmk : (QuotientGroup.mk (u y) : SqClass) =
        QuotientGroup.mk (Units.mk0 (alphaDual 65 Q) (alphaDual_ne_zero 65 Q)) := by
      rw [hu y, ← hQ]; rfl
    have h2' : padicParity 2 (QuotientGroup.mk (Units.mk0 (alphaDual 65 Q) (alphaDual_ne_zero 65 Q))) = 1 := by
      rw [← hmk]; exact congrArg Prod.fst heq
    have h5' : padicParity 5 (QuotientGroup.mk (Units.mk0 (alphaDual 65 Q) (alphaDual_ne_zero 65 Q))) =
        Multiplicative.ofAdd 1 := by
      rw [← hmk]; exact congrArg (fun p => p.2.1) heq
    have h13' : padicParity 13 (QuotientGroup.mk (Units.mk0 (alphaDual 65 Q) (alphaDual_ne_zero 65 Q))) = 1 := by
      rw [← hmk]; exact congrArg (fun p => p.2.2) heq
    rw [padicParity_mk_eq_one_iff Nat.prime_two, Units.val_mk0] at h2'
    rw [padicParity_mk_eq_one_iff hp13, Units.val_mk0] at h13'
    have h5_not : ¬ Even (padicValRat 5 (alphaDual 65 Q)) := by
      intro hev
      rw [← Units.val_mk0 (alphaDual_ne_zero 65 Q), ← padicParity_mk_eq_one_iff hp5] at hev
      change padicParity 5 (QuotientGroup.mk (Units.mk0 (alphaDual 65 Q) (alphaDual_ne_zero 65 Q))) = 1 at hev
      rw [hev] at h5'
      exact (by decide : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1) h5'.symm
    exact alphaDual_65_not_d5 Q h2' h5_not h13'
  let f : Set.range (alphaDualHom hnQ) → T := fun y =>
    ⟨(padicParity 2 (QuotientGroup.mk (u y)),
      padicParity 5 (QuotientGroup.mk (u y)),
      padicParity 13 (QuotientGroup.mk (u y))), hne_d5 y⟩
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    have hv_eq := congrArg Subtype.val h
    have hp2_eq : padicParity 2 (QuotientGroup.mk (u y₁)) =
        padicParity 2 (QuotientGroup.mk (u y₂)) := congrArg Prod.fst hv_eq
    have hp5_eq : padicParity 5 (QuotientGroup.mk (u y₁)) =
        padicParity 5 (QuotientGroup.mk (u y₂)) := congrArg (fun p => p.2.1) hv_eq
    have hp13_eq : padicParity 13 (QuotientGroup.mk (u y₁)) =
        padicParity 13 (QuotientGroup.mk (u y₂)) := congrArg (fun p => p.2.2) hv_eq
    let v : ℚˣ := (u y₁)⁻¹ * u y₂
    have hv_pos : 0 < (v : ℚ) := by
      rw [show (v : ℚ) = (u y₁ : ℚ)⁻¹ * (u y₂ : ℚ) by simp [v]]
      exact mul_pos (inv_pos.mpr (hu_pos y₁)) (hu_pos y₂)
    have hv_even : ∀ p : ℕ, p.Prime → Even (padicValRat p (v : ℚ)) := by
      intro p hp
      rw [← padicParity_mk_eq_one_iff hp]
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          map_mul, map_inv]
      by_cases hp2 : p = 2
      · subst hp2; rw [hp2_eq, inv_mul_cancel]
      · by_cases hp5ne : p = 5
        · subst hp5ne; rw [hp5_eq, inv_mul_cancel]
        · by_cases hp13ne : p = 13
          · subst hp13ne; rw [hp13_eq, inv_mul_cancel]
          · obtain ⟨Q₁, hQ₁⟩ := y₁.2
            obtain ⟨Q₂, hQ₂⟩ := y₂.2
            have hpS : p ∉ supportPrimes 65 := by
              intro hmem
              rw [supportPrimes, Nat.mem_primeFactors] at hmem
              have hdvd : p ∣ 2 * 5 * 13 := by simpa using hmem.2.1
              rcases hp.dvd_mul.mp hdvd with h25 | h13d
              · rcases hp.dvd_mul.mp h25 with h2d | h5d
                · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)
                · exact hp5ne ((Nat.prime_dvd_prime_iff_eq hp hp5).mp h5d)
              · exact hp13ne ((Nat.prime_dvd_prime_iff_eq hp hp13).mp h13d)
            have hq₁ : QuotientGroup.mk (u y₁) ∈ Q_S_2 (supportPrimes 65) := by
              rw [hu y₁, ← hQ₁]; exact alphaDualHom_mem_Q_S_2 (by norm_num) Q₁
            have hq₂ : QuotientGroup.mk (u y₂) ∈ Q_S_2 (supportPrimes 65) := by
              rw [hu y₂, ← hQ₂]; exact alphaDualHom_mem_Q_S_2 (by norm_num) Q₂
            rw [hq₁ p hp hpS, hq₂ p hp hpS, inv_one, one_mul]
    have hv1 : QuotientGroup.mk v = (1 : SqClass) := sqClass_eq_one_of_pos_even' hv_pos hv_even
    have heq : (QuotientGroup.mk (u y₁) : SqClass) = QuotientGroup.mk (u y₂) := by
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hv1
      exact inv_mul_eq_one.mp hv1
    exact Subtype.ext (Additive.toMul.injective (by rw [← hu y₁, ← hu y₂, heq]))
  have hle := Nat.card_le_card_of_injective f hf
  have hcardT : Nat.card T = 7 := by
    rw [Nat.card_eq_fintype_card]
    have e : T ≃ { x : ZMod 2 × ZMod 2 × ZMod 2 // x ≠ (0, 1, 0) } :=
      { toFun := fun ⟨⟨a, b, c⟩, h⟩ => ⟨(a.toAdd, b.toAdd, c.toAdd), fun h0 => h (by
          rcases Prod.ext_iff.mp h0 with ⟨ha, hbc⟩
          rcases Prod.ext_iff.mp hbc with ⟨hb, hc⟩
          ext1 <;> [exact ha; exact Prod.ext hb hc])⟩
        invFun := fun ⟨⟨a, b, c⟩, h⟩ => ⟨(Multiplicative.ofAdd a, Multiplicative.ofAdd b,
          Multiplicative.ofAdd c), fun h0 => h (by
          rcases Prod.ext_iff.mp h0 with ⟨ha, hbc⟩
          rcases Prod.ext_iff.mp hbc with ⟨hb, hc⟩
          ext1 <;> [exact ha; exact Prod.ext hb hc])⟩
        left_inv := fun ⟨⟨a, b, c⟩, _⟩ => rfl
        right_inv := fun ⟨⟨a, b, c⟩, _⟩ => rfl }
    rw [Fintype.card_congr e]
    decide
  exact hle.trans_eq hcardT

/-- Exact Mordell-Weil rank of `E_65 : y^2 = x^3 - 4225 x` is `2`. -/
theorem mwRank_65_eq_two : mwRank 65 = 2 := by
  have hbound : 4 * 2 ^ mwRank 65 ≤ 28 := by
    calc 4 * 2 ^ mwRank 65
        ≤ Nat.card (Set.range (alphaHom (by norm_num : (65 : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by norm_num : (65 : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le 65 (by norm_num)
      _ ≤ 4 * 7 := Nat.mul_le_mul card_range_alphaHom_65_le_four card_range_alphaDualHom_65_le_seven
      _ = 28 := by norm_num
  have hle : mwRank 65 ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ mwRank 65 := by omega
    have h8 : 8 ≤ 2 ^ mwRank 65 := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ mwRank 65 := Nat.pow_le_pow_right (by norm_num) hge3
    omega
  exact Nat.le_antisymm hle mwRank_65_ge_two

end RankTwoE65

end Bsd389a1
