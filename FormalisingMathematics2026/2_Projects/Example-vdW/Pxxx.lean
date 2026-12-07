import Mathlib.Order.Lattice.Nat
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic

/-! Copyright etc -/

open Set Finset Filter Ultrafilter

set_option linter.style.whitespace false
set_option linter.style.cdot false


/-
Given a number `r` of colors, `coloring` is a function
`ℕ → [r]₀ = {0, 1, 2, …, r-1}`.
-/
abbrev coloring (r : ℕ) := ℕ -> Fin r

/-
Given `m > 0`, an `m`-term arithmetic progression (AP)
with initial term `a₀` and common difference `d` and `m` terms is
`[m]₀ → ℕ `
-/
def AP (a₀ d m : ℕ) (_ : d > 0) :
(range m) → ℕ := fun i => a₀ + d * i

-- variable {m : ℕ}
-- #check (range m)


/-
Given a finite set `S` of natural numbers, a number `r` and an `r`-coloring `c`,
then `S` is monochromatic under `c` with color `t`,
if for all `i ∈ S`, we have `c(i) = t`.
-/
abbrev monochromatic_of_color {r m : ℕ} (_ : m > 0) (S : Set ℕ)
  (c : coloring r) (t : ℕ) : Prop := t < r ∧ ∀ i ∈ S, c i = t

/-
Given a finite set `S` of natural numbers, a number `r` and an `r`-coloring `c`,
then `S` is monochromatic under `c` if there is some color `t` such that
for all `i ∈ S`, we have `c(i) = t`.
-/
abbrev monochromatic {r m : ℕ} (hm : m > 0) (S : Set ℕ)
  (c : coloring r) : Prop :=
  ∃t, monochromatic_of_color hm S c t


/-
`c` has an `m`-term AP of color `t` in `[N]`: there are `a₀` and `d > 0` such that
the terms `a₀, a₀ + d, …, a₀ + (m-1)·d` all have color `t` and are less than `N`.
-/
abbrev has_mono_AP_of_color {r m : ℕ} (hm : m > 0) (c : coloring r) (N t : ℕ) : Prop :=
  ∃ a₀ d : ℕ, ∃ hd : d > 0,
    monochromatic_of_color hm (Set.range (AP a₀ d m hd)) c t ∧
    a₀ + (m - 1) * d < N

/-
`c` has an `m`-term AP of color `t` in `[N]`: there are `a₀` and `d > 0` such that
the terms `a₀, a₀ + d, …, a₀ + (m-1)·d` all have color `t` and are less than `N`.
-/
abbrev has_mono_AP {r m : ℕ} (hm : m > 0) (c : coloring r) (N : ℕ) : Prop :=
  ∃ t, has_mono_AP_of_color hm c N t

/-
(3) van der Waerden theorem for infinite domain:
For every `r, m ∈ ℕ`, every coloring `c : ℕ → [r]₀`
contains a monochromatic `m`-term AP.
-/
theorem van_der_Waerden_infinite_dom {r m : ℕ} (hm : m > 0)
  : ∀ c : coloring r, ∃ a₀ d : ℕ, ∃ hd : d > 0,
  monochromatic hm (Set.range (AP a₀ d m hd)) c
  := by
  have homothetic_copy := @Combinatorics.exists_mono_homothetic_copy (M:= ℕ) (κ := (Fin r))
  intro c
  specialize homothetic_copy (range m) c
  obtain ⟨ d, hd, a₀, t, h ⟩ := homothetic_copy
  use a₀, d
  -- rw [monochromatic]
  refine ⟨hd, ?_ ⟩
  use t
  apply And.intro
  · exact t.isLt
  · intro i hi
    dsimp [Set.range, AP] at hi
    obtain ⟨ j, hj ⟩  := hi
    specialize h j j.2
    rw [<-hj, <-h]
    apply congrArg
    apply congrArg
    simp only [Nat.nsmul_eq_mul]
    exact Nat.add_comm a₀ (d * ↑j)


example (A : Set ℕ) (hA : A ≠ ∅) : ∃ x, x ∈ A := by
  refine Set.nonempty_def.mp ?_
  exact Set.nonempty_iff_ne_empty.mpr hA



/-
(4) van der Waerden theorem for finite domain:
For every `r, m ∈ ℕ`, there exists `N ∈ ℕ`
such that every coloring `c : [N] → [r]₀`
contains a monochromatic `m`-term AP in `[N]`.
-/
theorem van_der_Waerden_finite_dom {m : ℕ} (r : ℕ) (hm : m > 0) :
  ∃ N : ℕ, ∀ c : coloring r,
  (has_mono_AP hm c N) := by
  let N_cof : Filter ℕ  := @cofinite ℕ
  have⟨ 𝒰, hU ⟩  := exists_le N_cof
  by_contra! h_contra

  /- C is a sequence of colorings. -/
  let C : ℕ → coloring r := by
    intro n
    let c_n := (h_contra n).choose
    have c_prop := (h_contra n).choose_spec
    exact c_n

  /- For all n, C n has no monochromatic AP. -/
  have hC : ∀ n,
    ∀ (t a₀ d : ℕ) (hd : d > 0),
    monochromatic_of_color hm
    (Set.range (AP a₀ d m hd)) (C n) t →
    n ≤ a₀ + (m - 1) * d := by
    intro n
    exact (h_contra n).choose_spec

  let A : ℕ -> (Fin r) -> Set ℕ := fun k t => {n | C n k = t}
  have hA : ∀ k, ∃! t, A k t ∈ 𝒰 := by
    intro k
    apply existsUnique_of_exists_of_unique
    · by_contra! hB
      have inter_in : (⋂ t, (A k t)ᶜ) ∈ 𝒰 := by
        apply Filter.iInter_mem.mpr
        intro t
        exact compl_mem_iff_notMem.mpr (hB t)
      have inter_empty : (⋂ t, (A k t)ᶜ) = ∅ := by
        ext n
        simp only [mem_iInter, mem_compl_iff, mem_empty_iff_false, iff_false, not_forall, not_not]
        use (C n k)
        rfl
      rw [inter_empty] at inter_in
      exact Ultrafilter.empty_notMem inter_in
    · intro t₁ t₂ h₁ h₂
      by_contra h₁₂
      have inter_empty : (A k t₁) ∩ (A k t₂) = ∅ := by
        ext n
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro (u₁: C n k = t₁) (u₂: C n k = t₂)
        rw [<-u₁,<-u₂] at h₁₂
        exact false_of_ne h₁₂
      have inter_in : (A k t₁) ∩ (A k t₂) ∈ 𝒰:= 𝒰.inter_sets h₁ h₂
      rw [inter_empty] at inter_in
      exact Ultrafilter.empty_notMem inter_in
  choose D hD₁ hD₂ using hA
  simp only at hD₁ hD₂
  have D_AP := van_der_Waerden_infinite_dom hm D
  obtain ⟨ a₀, d, hd, t, htr, h_mono ⟩ := D_AP
  simp only [Set.mem_range, AP, Subtype.exists, Finset.mem_range, exists_prop, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂] at h_mono
  let S : (Fin m) → Set ℕ :=
    fun i => {n | C n (a₀ + i.val * d) = t}
  have hS : ∀i, S i ∈ 𝒰 := by
    intro i
    dsimp [S]
    specialize hD₁ (a₀ + i * d)
    dsimp [A] at hD₁
    grind
  have hSS := Filter.iInter_mem.mpr hS
  let T : (Set ℕ) := (Finset.range (a₀ + (m-1) * d))ᶜ

  have hT : T ∈ N_cof := by
    dsimp [N_cof, T]
    simp only [coe_range, compl_Iio, mem_cofinite, compl_Ici, finite_Iio]

  have hTT : T ∈ 𝒰:= Ultrafilter.mem_coe.mp (hU hT)

  have hST : (T ∩ (⋂ i, S i)) ∈ 𝒰 := by
    apply 𝒰.inter_sets hTT hSS
  -- have := 𝒰.neBot'
  have h_nonemp : (T ∩ (⋂ i, S i)) ≠ ∅ := by
    by_contra
    rw [this] at hST
    exact Ultrafilter.empty_notMem hST
  obtain ⟨ n, hn ⟩  := nonempty_iff_ne_empty.mpr h_nonemp
  -- have c_n := C n
  have fact₁ : (a₀ + (m-1) * d) < n := by
    have hn₁ := hn.1
    -- rw [T] at hn₁


    sorry
  have fact₂ : (∀ i < m, (C n (a₀ + d * i)) = t) := sorry
  specialize hC n t a₀ d hd
  simp only [and_imp, htr, Set.mem_range, AP, Subtype.exists, Finset.mem_range, exists_prop,
    forall_exists_index, forall_apply_eq_imp_iff₂, forall_const] at hC

  specialize hC fact₂
  linarith


/-
the van der Waerden of k and l, `vdW(k,l)` is the smallest `n` so that:
For every `r, m ∈ ℕ`, any coloring `c : [N] → [r]₀`
contains a monochromatic `m`-term AP in `[N]`.
-/
noncomputable def vdW (r m : ℕ) (_ : r > 0) (hm : m > 0) : ℕ :=
  sInf { N : ℕ | N > 0 ∧
        ∀ c: coloring r,
        has_mono_AP hm c N
        }

example { a : ℕ } { A : Set ℕ} {ha: A.Nonempty}: sInf A = a -> a ∈ A :=
  fun a_1 ↦ mem_of_eq_of_mem (id (Eq.symm a_1)) (Nat.sInf_mem ha)


theorem van_der_Waerden_finite_dom_pos {m : ℕ} (r : ℕ) (hr : r > 0) (hm : m > 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ c : coloring r, has_mono_AP hm c N := by
  obtain ⟨N, hN⟩ := van_der_Waerden_finite_dom r hm
  obtain ⟨t, a₀, d, _, _, hlt⟩ := hN (fun _ => ⟨0, hr⟩)
  exact ⟨N, by omega, hN⟩

theorem vdW_pos (r m : ℕ) (hr : r > 0) (hm : m > 0) : 0 < vdW r m hr hm  := by
  refine Nat.zero_lt_of_ne_zero ?_
  by_contra h
  let A:= { N : ℕ | N > 0 ∧ ∀ c : coloring r, has_mono_AP hm c N }
  obtain ⟨N, hN⟩ := van_der_Waerden_finite_dom r hm
  let zero_fun : coloring r := (fun _ => ⟨0, hr⟩)
  obtain ⟨t, ht⟩ := hN zero_fun
  have h_0N : 0 < N:= by omega
  have hNA : N ∈ A:= by
    simp only [gt_iff_lt, mem_ofPred, A]; exact ⟨ h_0N , hN⟩
  have hA_nonempty : A.Nonempty := Set.nonempty_of_mem hNA
  have h₂: vdW r m hr hm ∈ A := Nat.sInf_mem hA_nonempty
  rw [h] at h₂
  exact Nat.not_succ_le_zero 0 h₂.1

/-
the van der Waerden of k and l, `vdW(k,l)` is the smallest `n` so that:
any 2-coloring of `{1,…,n}` into red and blue has a `k`-term red AP or
an `l`-term blue AP.
-/
noncomputable def vdW_mixed (k l : ℕ) (hk : k > 0) (hl : l > 0) : ℕ :=
  sInf { N : ℕ | N > 0 ∧
        ∀ c: coloring 2,
        has_mono_AP_of_color hk c N 0
        ∨
        has_mono_AP_of_color hl c N 1
        }

/-
v(k, ℓ) ≤ W2(max{k, ℓ})
-/
lemma vdW_mixed_finite (k l : ℕ) (hk : k > 0) (hl : l > 0) (hm : max k l > 0) :
  vdW_mixed k l hk hl ≤ (vdW 2 (max k l)) Nat.zero_lt_two (lt_sup_of_lt_left hk)  := by
  let N := vdW_mixed k l hk hl
  obtain ⟨ M, hM ⟩ := van_der_Waerden_finite_dom 2 hm
  apply Nat.sInf_le
  simp only [gt_iff_lt, mem_ofPred_eq]

  constructor
  · exact vdW_pos 2 (max k l) Nat.zero_lt_two (lt_sup_of_lt_left hk)
  · intro c
    -- have hAP := hN.2 c
    specialize hM c
    obtain ⟨t, a₀, d, hd, g⟩ := hM
    have := g.1.1
    -- grind

    by_cases h : t = 0
    ·
      -- grind
      apply Or.inl
      subst h
      use a₀, d, hd
      -- simp


      sorry


    · sorry

theorem Pxxx (k l : ℕ ) (hk : k > 0)
(hn : k ≥ l) (hm : l ≥ 2):
 vdW_mixed k l hk (by omega) ≥ vdW_mixed (k + 1) (l - 1) (by omega) (by omega) := by
  sorry
