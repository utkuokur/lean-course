/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Kevin Buzzard, Bhavik Mehta
-/
-- Modified by Utku Okur, 2026
module

public import Mathlib.Tactic -- imports all of the tactics in Lean's maths library

/-!
# Lecture 9: Tactic Proofs
-/

set_option linter.style.longLine.maxLineLength 80 -- for lectures

@[expose] public section


/-
When writing longer tactic proofs, it will be important to be aware of
mathlib's powerful tactics and to know how to deploy them effectively.

* `simp` repeatedly simplifies with any imported theorems that have been
  tagged with `@[simp]` as well as any results provided in square brackets.
  Variants include `simp only` which only uses the results provided in the
  square brackets, `simpa` which will close the resulting goal by finding
  a matching assumption, and `simpa using h` which will simplify both `h`
  and the goal and then close the goal with `exact h`.
* `ring` can prove equations in commutative rings.
-/

example (n : ℕ) : ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-
* `norm_num` can prove numerical goals by normalizing numerical expressions.
* `fun_prop` proves function properties like continuity and differentiability.
-/

/- Note: There is no shortcut notation for Set.Icc currently in mathlib -/

example : ∃ x ∈ Set.Icc (1.3 : ℝ) (1.4 : ℝ), x ^ 3 - x - 1 = 0 := by
  apply intermediate_value_Icc
  · norm_num
  · fun_prop
  · simp ; norm_num

/-
The next pair of tactics deals with coercions. A coercion is a function that
has been registered as an instance so that Lean can apply it automatically.

* `push_cast` pushes coercions inward.
-/

#check Nat.cast
#check Int.cast

example (x : ℕ) (y : ℤ) :
@Int.cast ℝ _ ( (@Nat.cast ℤ _ x) - y )
=
(@Int.cast ℝ _ x) - (@Int.cast ℝ _ y) :=
  Int.cast_sub (↑x) y

example (x : ℕ) (y : ℤ) :
(x - y : ℤ)
=
(x - y : ℝ) := by
  push_cast
  rfl

/-
* `norm_cast` pulls coercions outward.
-/

example (x : ℕ) (y : ℤ) (h : (x : ℝ) < (y : ℝ)) : (x : ℝ) ≤ (y : ℝ) - 1 := by
  norm_cast at h ⊢
  simpa

/-
* `positivity` proves goals of the form `0 ≤ x`, `0 < x`, and `x ≠ 0`.
  It work algorithmically, combining simpler positivity results.
-/

example (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  positivity

/-
* `linarith` proves linear inequalities over linearly ordered commutative rings.
-/

example (x y : ℚ) (h1 : 0 < x + y) (h2 : 0 < x - y) : 0 < x := by
  linarith

/-
* `grw` is a generalization of `rw` that supports inequalities.
-/

example (x y : ℝ) : |Real.sin (x + y)| ≤ |Real.sin x| + |Real.sin y| := by
  grw [Real.sin_add]
  grw [abs_add_le]
  grw [abs_mul, abs_mul,
    Real.abs_cos_le_one, Real.abs_cos_le_one, mul_one, one_mul]

#check inf_le_right

example {R : Type*} [CommRing R] (I J : Ideal R) (h : I ⊔ J = ⊤) :
    I * J = I ⊓ J := by
  apply le_antisymm
  · apply Ideal.mul_le_inf
  · rw [← Ideal.mul_top (I ⊓ J), ← h, Ideal.mul_sup]
    apply sup_le
    · grw [inf_le_right]
      grw [ mul_comm]
    · grw [inf_le_left]

/-
* `push Not` pushes negations inward.
* `by_contra!` does `by_contra` and then `push Not`
-/

example (S : Set ℝ) (a : ℝ) (is_lub : ∀ x, (∀ y ∈ S, y ≤ x) → a ≤ x) :
    ∀ ε > 0, ∃ x ∈ S, a - ε < x := by
  intro ε hε
  specialize is_lub (a - ε)
  by_contra! h
  specialize is_lub h
  linarith

/-
* `contrapose` uses contraposition to swap a given hypothesis with the goal.
* `contrapose!` does `contrapose` and then `push Not`
-/

example (S : Set ℝ) (a : ℝ) (is_lub : ∀ x, (∀ y ∈ S, y ≤ x) → a ≤ x) :
    ∀ ε > 0, ∃ x ∈ S, a - ε < x := by
  intro ε hε
  specialize is_lub (a - ε)
  contrapose! is_lub
  exact ⟨is_lub, by linarith⟩

/-
* `grind` is a powerful tactic that uses library lemmas tagged with `@[grind]`
  to assemble equalities, inequalities, and logical facts. `grind` also has
  solvers for domains like linear arithmetic and commutative rings.
-/

example (a b c d : ℝ) (h_add : a + b = c + d) (h_mul : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  grind

example {α : Type*} (A B C : Set α) :
    (A ∪ B) ∩ (B ∪ C) ∩ (C ∪ A) = (A ∩ B) ∪ (B ∩ C) ∪ (C ∩ A) := by
  grind

/-
A few more points of guidance:

* Use the right tactic for the job. Prefer focused tactics over general tactics.
* The usage of tactics should help communicate the structure of the proof.
  Edge-cases and side goals should be closed quickly with automation, whereas
  important steps and key theorems should be highlighted with focused tactics.
* Tactics can be classified as rigid (predictable and focused) or flexible
  (unpredictable and general).

  `rigid`               `flexible`
  predictable <-------> unpredictable
  focused     <-------> general

  For example, `simp` and `grind` are classified as
  flexible since they draw upon all of mathlib and their behavior can change as
  the library changes and more `@[simp]` and `@[grind]` tags are added. Flexible
  tactics (like `simp` and `grind`) with unpredictable output should not not be
  used before rigid tactics (like `rw`) that are sensitive to the exact state.

Here are two examples about convergence of sequences. Convergence is formalized
using filters. E.g., `Filter.Tendsto f Filter.atTop (nhds 0)` means that `f(x)`
tends to `0` as `x` tends to `+∞`. This avoids needing separate definitions
for each variety of limit. These examples have slick proofs using filters,
but you can give a more traditional proof by using `Metric.tendsto_atTop`.
-/

-- #check Metric.tendsto_atTop
-- #check exists_nat_ge

open Filter

-- #check inv_lt_of_inv

example : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  simp only [ge_iff_le, one_div, dist_zero_right, norm_inv, Real.norm_eq_abs]
  obtain ⟨ N, nH ⟩  := exists_nat_ge (ε⁻¹)
  use N
  intro n hn
  apply inv_lt_of_inv_lt₀
  · assumption
  · grw [nH]
    have h₃ : (n: ℝ) + 1 > 0 := by positivity
    have h₂ : ( |(n: ℝ) + 1| = ((n: ℝ) + 1) ) := abs_of_pos h₃
    rw [h₂]
    norm_cast
    linarith

-- example : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (nhds 0) := by
--   rw [Metric.tendsto_atTop]
--   intro ε hε
--   -- use
--   simp only [ge_iff_le, one_div, dist_zero_right, norm_inv, Real.norm_eq_abs]
--   have ep_inv : ℝ := ε⁻¹
--   by_contra! h
--   -- specialize h
--   sorry
-- #check dist_ne_zero
-- #check Int.pairwise_one_le_dist


example {b : ℝ} {hb : b ≥ 0} {h : ∀ ε > 0, b < ε} : b = 0 := by
  apply le_antisymm
  · exact forall_gt_iff_le.mp h
  · assumption

example : ¬ ∃ a, Tendsto (fun n : ℕ ↦ (-1) ^ n) atTop (nhds a) := by
  --
  by_contra h
  obtain ⟨ a, ha ⟩ := h
  rw [Metric.tendsto_atTop] at ha
  specialize ha (1/2)
  simp only [one_div, gt_iff_lt, inv_pos, Nat.ofNat_pos,
    ge_iff_le, Int.reduceNeg, forall_const] at ha
  obtain ⟨N, hN ⟩ := ha
  have h_con : ∀ (n : ℕ), N ≤ n → (-1) ^ n = a := by
    intro n hnN
    have := @Int.pairwise_one_le_dist ((-1) ^ n) a
    grind
    -- grind [Int.pairwise_one_le_dist, Pairwise]
  by_cases ha : a = 1
  · subst ha
    by_cases h_ev : Even N
    · specialize h_con (N+1)
      simp at h_con
      have : (-1) ^ N = 1 := Even.neg_one_pow h_ev
      grind
    · simp only [Nat.not_even_iff_odd] at h_ev
      specialize h_con N
      simp at h_con
      simp only [Int.reduceNeg, Odd.neg_one_pow h_ev, reduceCtorEq] at h_con
  · by_cases h_ev : Even N
    · specialize h_con (N)
      simp at h_con
      have : (-1) ^ N = 1 := Even.neg_one_pow h_ev
      grind
    · simp only [Nat.not_even_iff_odd] at h_ev
      specialize h_con (N+1)
      simp only [le_add_iff_nonneg_right, zero_le,
      Int.reduceNeg, forall_const] at h_con
      apply ha
      rw [<-h_con, pow_succ, Odd.neg_one_pow h_ev]
      norm_num
