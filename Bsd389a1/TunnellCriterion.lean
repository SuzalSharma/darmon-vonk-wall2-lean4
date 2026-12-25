import Mathlib.Tactic

/-!
# Tunnell's Ternary Quadratic Form Criterion

Defines Tunnell's computable ternary quadratic form counts `tunnellA`, `tunnellB`,
`tunnellC`, `tunnellD` and predicate `SatisfiesTunnell`, proves the general mod-8
theorems (`n ≡ 5, 6, 7 (mod 8)`), and verifies exact counts on `n = 1, 2, 3, 34, 41, 65`.
-/

namespace Bsd389a1

section TunnellCriterion

private def tunnellCountAux (a b c target bx by_ bz : ℕ) : ℕ :=
  (List.range (bx + 1)).foldl (fun acc x =>
    let wx := if x = 0 then 1 else 2
    (List.range (by_ + 1)).foldl (fun acc2 y =>
      let wy := if y = 0 then 1 else 2
      (List.range (bz + 1)).foldl (fun acc3 z =>
        if a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = target then
          acc3 + wx * wy * (if z = 0 then 1 else 2)
        else acc3) acc2) acc) 0

def tunnellCount (a b c target : ℕ) : ℕ :=
  tunnellCountAux a b c target
    (Nat.sqrt (target / a)) (Nat.sqrt (target / b)) (Nat.sqrt (target / c))

def tunnellA (n : ℕ) : ℕ := tunnellCount 2 1 8 n

def tunnellB (n : ℕ) : ℕ := tunnellCount 2 1 32 n

def tunnellC (m : ℕ) : ℕ := tunnellCount 4 1 8 m

def tunnellD (m : ℕ) : ℕ := tunnellCount 4 1 32 m

def SatisfiesTunnell (n : ℕ) : Prop :=
  if n % 2 = 1 then tunnellA n = 2 * tunnellB n
  else tunnellC (n / 2) = 2 * tunnellD (n / 2)

instance (n : ℕ) : Decidable (SatisfiesTunnell n) :=
  inferInstanceAs (Decidable (if n % 2 = 1 then tunnellA n = 2 * tunnellB n
    else tunnellC (n / 2) = 2 * tunnellD (n / 2)))

private lemma sq_mod_eight_nat (u : ℕ) :
    u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := by
  have hmod : u ^ 2 % 8 = ((u % 8) * (u % 8)) % 8 := by
    rw [pow_two, Nat.mul_mod]
  rw [hmod]
  have hr : u % 8 = 0 ∨ u % 8 = 1 ∨ u % 8 = 2 ∨ u % 8 = 3 ∨
      u % 8 = 4 ∨ u % 8 = 5 ∨ u % 8 = 6 ∨ u % 8 = 7 := by omega
  rcases hr with h | h | h | h | h | h | h | h <;> simp [h]

private lemma sq_mod_four_nat (u : ℕ) : u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := by
  have hmod : u ^ 2 % 4 = ((u % 4) * (u % 4)) % 4 := by
    rw [pow_two, Nat.mul_mod]
  rw [hmod]
  have hr : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> simp [h]

private lemma foldl_const {α : Type*} (l : List α) (f : ℕ → α → ℕ) (init : ℕ)
    (hstep : ∀ acc a, f acc a = acc) : l.foldl f init = init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldl_cons, hstep init a]
    exact ih init

private lemma tunnellCount_eq_zero_of_impossible (a b c target : ℕ)
    (himp : ∀ x y z : ℕ, a * x ^ 2 + b * y ^ 2 + c * z ^ 2 ≠ target) :
    tunnellCount a b c target = 0 := by
  unfold tunnellCount tunnellCountAux
  apply foldl_const
  intro acc x
  apply foldl_const
  intro acc2 y
  apply foldl_const
  intro acc3 z
  simp [himp]

private lemma tunnellCount_eq_zero_of_mod_eight_odd (c target : ℕ)
    (hc : 8 ∣ c) (ht : target % 8 = 5 ∨ target % 8 = 7) :
    tunnellCount 2 1 c target = 0 := by
  apply tunnellCount_eq_zero_of_impossible
  intro x y z heq
  rw [one_mul] at heq
  have hx := sq_mod_eight_nat x
  have hy := sq_mod_eight_nat y
  obtain ⟨k, rfl⟩ := hc
  have hmod := congrArg (· % 8) heq
  have hc0 : (8 * k * z ^ 2) % 8 = 0 := by
    rw [mul_assoc]
    exact Nat.mul_mod_right 8 (k * z ^ 2)
  rw [Nat.add_mod, Nat.add_mod (2 * x ^ 2), hc0, Nat.add_zero, Nat.mod_mod,
      Nat.mul_mod] at hmod
  omega

theorem satisfiesTunnell_of_mod_eight_eq_five (n : ℕ) (h : n % 8 = 5) :
    SatisfiesTunnell n := by
  unfold SatisfiesTunnell
  have hn2 : n % 2 = 1 := by omega
  simp only [hn2, ↓reduceIte]
  have hA : tunnellA n = 0 :=
    tunnellCount_eq_zero_of_mod_eight_odd 8 n (dvd_refl 8) (Or.inl h)
  have hB : tunnellB n = 0 :=
    tunnellCount_eq_zero_of_mod_eight_odd 32 n ⟨4, by norm_num⟩ (Or.inl h)
  rw [hA, hB]

theorem satisfiesTunnell_of_mod_eight_eq_seven (n : ℕ) (h : n % 8 = 7) :
    SatisfiesTunnell n := by
  unfold SatisfiesTunnell
  have hn2 : n % 2 = 1 := by omega
  simp only [hn2, ↓reduceIte]
  have hA : tunnellA n = 0 :=
    tunnellCount_eq_zero_of_mod_eight_odd 8 n (dvd_refl 8) (Or.inr h)
  have hB : tunnellB n = 0 :=
    tunnellCount_eq_zero_of_mod_eight_odd 32 n ⟨4, by norm_num⟩ (Or.inr h)
  rw [hA, hB]

private lemma tunnellCount_eq_zero_of_mod_four_eq_three (c target : ℕ)
    (hc : 4 ∣ c) (ht : target % 4 = 3) :
    tunnellCount 4 1 c target = 0 := by
  apply tunnellCount_eq_zero_of_impossible
  intro x y z heq
  rw [one_mul] at heq
  have hy := sq_mod_four_nat y
  obtain ⟨k, rfl⟩ := hc
  have hmod := congrArg (· % 4) heq
  have hc0 : (4 * k * z ^ 2) % 4 = 0 := by
    rw [mul_assoc]
    exact Nat.mul_mod_right 4 (k * z ^ 2)
  have h4x : (4 * x ^ 2) % 4 = 0 := Nat.mul_mod_right 4 (x ^ 2)
  rw [Nat.add_mod, Nat.add_mod (4 * x ^ 2), hc0, h4x, Nat.zero_add, Nat.add_zero,
      Nat.mod_mod, Nat.mod_mod] at hmod
  omega

theorem satisfiesTunnell_of_mod_eight_eq_six (n : ℕ) (h : n % 8 = 6) :
    SatisfiesTunnell n := by
  unfold SatisfiesTunnell
  have hn2 : ¬ (n % 2 = 1) := by omega
  simp only [hn2, ↓reduceIte]
  have hm4 : (n / 2) % 4 = 3 := by omega
  have hC : tunnellC (n / 2) = 0 :=
    tunnellCount_eq_zero_of_mod_four_eq_three 8 (n / 2) ⟨2, by norm_num⟩ hm4
  have hD : tunnellD (n / 2) = 0 :=
    tunnellCount_eq_zero_of_mod_four_eq_three 32 (n / 2) ⟨8, by norm_num⟩ hm4
  rw [hC, hD]

theorem not_satisfiesTunnell_1 : ¬ SatisfiesTunnell 1 := by decide

theorem not_satisfiesTunnell_2 : ¬ SatisfiesTunnell 2 := by decide

theorem not_satisfiesTunnell_3 : ¬ SatisfiesTunnell 3 := by
  unfold SatisfiesTunnell tunnellA tunnellB tunnellCount
  rw [show (3 / 2 : ℕ).sqrt = 1 by norm_num,
      show (3 / 1 : ℕ).sqrt = 1 by norm_num,
      show (3 / 8 : ℕ).sqrt = 0 by norm_num]
  decide

theorem satisfiesTunnell_34 : SatisfiesTunnell 34 := by
  unfold SatisfiesTunnell tunnellC tunnellD tunnellCount
  rw [show (34 / 2 : ℕ) = 17 by norm_num,
      show (17 / 4 : ℕ).sqrt = 2 by norm_num,
      show (17 / 1 : ℕ).sqrt = 4 by norm_num,
      show (17 / 8 : ℕ).sqrt = 1 by norm_num,
      show (17 / 32 : ℕ).sqrt = 0 by norm_num]
  decide

theorem satisfiesTunnell_41 : SatisfiesTunnell 41 := by
  unfold SatisfiesTunnell tunnellA tunnellB tunnellCount
  rw [show (41 / 2 : ℕ).sqrt = 4 by norm_num,
      show (41 / 1 : ℕ).sqrt = 6 by norm_num,
      show (41 / 8 : ℕ).sqrt = 2 by norm_num,
      show (41 / 32 : ℕ).sqrt = 1 by norm_num]
  decide

theorem satisfiesTunnell_65 : SatisfiesTunnell 65 := by
  unfold SatisfiesTunnell tunnellA tunnellB tunnellCount
  rw [show (65 / 2 : ℕ).sqrt = 5 by norm_num,
      show (65 / 1 : ℕ).sqrt = 8 by norm_num,
      show (65 / 8 : ℕ).sqrt = 2 by norm_num,
      show (65 / 32 : ℕ).sqrt = 1 by norm_num]
  decide +kernel

end TunnellCriterion

end Bsd389a1
