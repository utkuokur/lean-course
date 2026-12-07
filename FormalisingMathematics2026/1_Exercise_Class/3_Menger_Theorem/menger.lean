import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic

/-!
Higher connectivity and Menger's theorem
(M. Kroeker, *Structural and Algorithmic Graph Theory II*, Lecture Notes 2026, Section 2).
-/

set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.style.header false

/-!
# Higher connectivity and Menger's theorem

This file formalises Section 2 of the lecture notes:
separations, `k`-connectivity, Proposition 2.1, and Menger's theorem in its three forms.

**Menger's Theorem** (notes, p. 5). *For any graph `G` and `S, T ⊆ V(G)`, there exists a
collection of `κ_G(S, T)` disjoint `(S, T)`-paths in `G`.*

**Menger's Theorem (Version 2)** (notes, p. 6). *For any graph `G` and non-adjacent vertices
`x, y` of `G`, there exists a set of `κ_G(x, y)` internally disjoint `(x, y)`-paths in `G`.*

**Global Version** (notes, p. 7). *For `k ∈ ℕ` and a graph `G` on at least `k + 1` vertices,
the following are equivalent: (1) `G` is `k`-connected; (2) `G` has no proper
`(k - 1)`-separation; (3) any two non-adjacent vertices are joined by `k` internally disjoint
paths.*

## Simple graphs

As in `kurtowski.lean`, every graph is a `SimpleGraph` of Mathlib: no loops, no parallel
edges. Nothing is lost for Section 2: loops play no role in separations or paths, and a path
uses at most one of a bundle of parallel edges. The vertex type `V` is finite, and all vertex
sets are `Finset`s, so that the order `#(A ∩ B)` of a separation is a natural number.

## Dictionary between the notes and this file

| notes                                           | this file                                |
| ----------------------------------------------- | ---------------------------------------- |
| a separation `(A, B)` of `G`                    | `G.IsSeparation A B`                     |
| the separator `A ∩ B`, the order `|A ∩ B|`      | `A ∩ B`, `#(A ∩ B)`                      |
| a `k`-separation                                | `G.IsKSeparation k A B`                  |
| a proper separation                             | `IsProper A B`                           |
| `G - X`, deletion of the vertices in `X`        | `G.deleteVerts X`                        |
| `G` is `k`-connected                            | `G.IsKConnected k`                       |
| Proposition 2.1                                 | `isKConnected_iff`                       |
| Proposition 2.1, in the words of the notes      | `isKConnected_iff_no_proper_separation`  |
| an `(S, T)`-path                                | `G.STPath S T`                           |
| `k` disjoint `(S, T)`-paths                     | `G.HasDisjointPaths k S T`               |
| `κ_G(S, T)`                                     | `G.kappa S T`                            |
| `κ_G(S, T)` bounds the number of disjoint paths | `le_kappa_of_hasDisjointPaths`           |
| Menger's Theorem                                | `menger`, `hasDisjointPaths_iff`         |
| `κ_G(x, y)` for non-adjacent `x, y`             | `G.kappaVert x y`                        |
| internally disjoint `(x, y)`-paths              | `InternallyDisjoint`                     |
| `k` internally disjoint `(x, y)`-paths          | `G.HasInternallyDisjointPaths k x y`     |
| Menger's Theorem (Version 2)                    | `menger_vertex`                          |
| Global Version of Menger's Theorem              | `menger_global`                          |
| an edge-cut, `λ_G(s, t)`                        | `G.IsEdgeCut F`, `G.lambda s t`          |
| edge-disjoint `(s, t)`-paths                    | `EdgeDisjoint`                           |
| `k` edge-disjoint `(s, t)`-paths                | `G.HasEdgeDisjointPaths k s t`           |
| Menger's Theorem for Edge-Connectivity          | `menger_edge` (statement; proof `sorry`) |

## What is proved in this file

* Part 1: separations, `IsSeparation.symm`, `IsSeparation.mem_of_adj` (a neighbour of a vertex
  of `A \ B` lies in `A`), and `IsSeparation.exists_mem_inter_of_walk`: a walk from `A` to `B`
  passes through the separator.
* Part 2: `k`-connectivity, and Proposition 2.1 (`isKConnected_iff`). The two halves are
  `IsSeparation.not_connected_deleteVerts` and `exists_isSeparation_of_not_connected`.
* Part 3: `(S, T)`-paths, `κ_G(S, T)`, and the easy direction of Menger's theorem,
  `le_kappa_of_hasDisjointPaths`: `κ_G(S, T)` is an upper bound for the number of disjoint
  `(S, T)`-paths.
* Parts 4 and 5: the proof of Menger's theorem (`menger`), by induction on the number of edges.
* Part 6: Version 2 (`menger_vertex`), derived from Menger's theorem as in the notes.
* Part 7: the Global Version (`menger_global`), and the consequences
  `IsKConnected.hasDisjointPaths`, `IsKConnected.hasInternallyDisjointPaths`.
* Part 8: edge-cuts, `λ_G(s, t)`, the easy direction `le_lambda_of_hasEdgeDisjointPaths`, and
  the statement of Menger's theorem for edge-connectivity. Its proof is an exercise in the notes
  (Exercise Sheet 2); here it is left as `sorry`, with the standard proof idea in the docstring.
* Part 9: exercises with solutions.

## The proof of Menger's theorem

The notes prove Menger's theorem by induction on `|E(G)|`: for an edge `e = xy`, either the
contraction `G / e` has `k = κ_G(S, T)` disjoint paths, or (Claim 2.1.2) `G` has a
`k`-separation `(A, B)` with `x, y ∈ A ∩ B`, and the induction hypothesis applied to
`G[A] \ e` and `G[B] \ e` gives two families of `k` disjoint paths, which are concatenated.

The proof in this file (Parts 4 and 5) follows the same plan, with one change: instead of the
contraction `G / e` we use the deletion `G - e` (this is the proof of F. Göring, *Short proof of
Menger's theorem*, Discrete Math. 219 (2000)). Contraction changes the vertex type in Lean,
whereas deletion keeps the vertex type `V`, so that the whole induction takes place among the
graphs `SimpleGraph V`. In detail:

* If `κ_{G - e}(S, T) ≥ k`, the induction hypothesis for `G - e` gives `k` disjoint paths of
  `G - e`, which are paths of `G` (`HasDisjointPaths.mono`).
* Otherwise `G - e` has a separation `(A', B')` of order `< k` with `S ⊆ A'`, `T ⊆ B'`, which
  is not a separation of `G`; so `x ∈ A' \ B'` and `y ∈ B' \ A'`, say. Put
  `X = A' ∩ (B' ∪ {x})` and `Y = B' ∩ (A' ∪ {y})`; both have at most `k` elements. The
  analogue of Claim 2.1.2 is `le_kappa_restrict`: `κ_{G[A']}(S, X) ≥ k` and
  `κ_{G[B']}(Y, T) ≥ k`. Here `G[A']` is `G.restrict A'`, the graph on `V` whose edges are the
  edges of `G` inside `A'`; it has fewer edges than `G` because `y ∉ A'`.
* The induction hypothesis gives `k` disjoint `(S, X)`-paths in `G[A']` and `k` disjoint
  `(Y, T)`-paths in `G[B']`. Since `|X|, |Y| ≤ k`, every vertex of `X` is the last vertex of
  exactly one path of the first family, and every vertex of `Y` is the first vertex of exactly
  one path of the second family. Concatenating the two paths through each vertex of
  `A' ∩ B'`, and the path ending in `x` with the edge `xy` and the path starting in `y`, gives
  `k` disjoint `(S, T)`-paths of `G` (`STPath.glue`, `hasDisjointPaths_of_glue`).

For Version 2 the notes work with `X = N(x) ∪ {x}` and `Y = N(y) ∪ {y}` inside `G`. We work
instead with `N(x)` and `N(y)` inside `G - x - y` (`kappaVert_eq_kappa_restrict`); the
`(N(x), N(y))`-paths then avoid `x` and `y`, and prepending `x` and appending `y` gives the
internally disjoint `(x, y)`-paths.

## Revision of Lectures 1 - 7

Wherever possible the proofs use only the tactics of Lectures 1 - 7:

* Lecture 1: `exact`, `intro`
* Lecture 2: `apply`, `specialize`, `have`, `suffices`, `left`, `right`, `constructor`,
  `rcases`, `by_contra`, `by_cases`
* Lecture 3: `use`, `def`, `theorem`, `∃`, `∀`, types and terms
* Lecture 4: `rfl`, `rw`, `induction`, `↔`, `calc`
* Lecture 5: `refine`, term mode, anonymous constructors `⟨_, _⟩`, `fun x ↦ _`
* Lecture 6: functions, sets, `Finset`s (`s ⊆ t`, `s ∩ t`, `s \ t`, `#s`), `simp`
* Lecture 7: `structure` (`IsSeparation`, `STPath`), bundling data with proofs

The only other tactics are `rintro`/`obtain` (short forms of `intro` + `rcases`), `push Not`,
`omega` (linear arithmetic in `ℕ`), `tauto` (propositional logic), `choose` (turning a
`∀ i, ∃ x, P i x` into a function), `split_ifs` (case analysis on an `if`), and `tfae_have`/
`tfae_finish` for the Global Version.
-/

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {A B S T X Y : Finset V} {x y : V} {k n : ℕ}

/-! ## Part 1: separations -/

variable (G) in
/-- A *separation* of `G` is a pair `(A, B)` of vertex sets with `A ∪ B = V(G)` such that no edge
of `G` has one end in `A \ B` and the other in `B \ A`. -/
structure IsSeparation (A B : Finset V) : Prop where
  union_eq : A ∪ B = univ
  not_adj : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b

variable (G) in
/-- A `k`-separation: a separation of order `#(A ∩ B) ≤ k`. -/
def IsKSeparation (k : ℕ) (A B : Finset V) : Prop :=
  G.IsSeparation A B ∧ #(A ∩ B) ≤ k

/-- A pair `(A, B)` is *proper* if `A \ B` and `B \ A` are both nonempty. -/
def IsProper (A B : Finset V) : Prop :=
  (A \ B).Nonempty ∧ (B \ A).Nonempty

theorem IsSeparation.symm (h : G.IsSeparation A B) : G.IsSeparation B A where
  union_eq := by rw [union_comm]; exact h.union_eq
  not_adj := fun b hb a ha hadj ↦ h.not_adj a ha b hb hadj.symm

theorem IsProper.symm (h : IsProper A B) : IsProper B A := ⟨h.2, h.1⟩

theorem IsSeparation.mem_or_mem (h : G.IsSeparation A B) (v : V) : v ∈ A ∨ v ∈ B := by
  have hv : v ∈ A ∪ B := by rw [h.union_eq]; exact mem_univ v
  exact mem_union.1 hv

/-- The most useful form of the second condition: a neighbour of a vertex of `A \ B` lies in
`A`. -/
theorem IsSeparation.mem_of_adj (h : G.IsSeparation A B) {a b : V} (ha : a ∈ A) (haB : a ∉ B)
    (hab : G.Adj a b) : b ∈ A := by
  by_contra hbA
  have hb : b ∈ B := (h.mem_or_mem b).resolve_left hbA
  exact h.not_adj a (mem_sdiff.2 ⟨ha, haB⟩) b (mem_sdiff.2 ⟨hb, hbA⟩) hab

variable (G) in
theorem isSeparation_univ_left (B : Finset V) : G.IsSeparation univ B where
  union_eq := by rw [eq_univ_iff_forall]; intro v; exact mem_union_left _ (mem_univ v)
  not_adj := by
    intro a ha b hb
    rw [mem_sdiff] at hb
    exact absurd (mem_univ b) hb.2

variable (G) in
theorem isSeparation_univ_right (A : Finset V) : G.IsSeparation A univ :=
  (G.isSeparation_univ_left A).symm

/-- A separation of `G` is a separation of every subgraph `H ≤ G`. -/
theorem IsSeparation.anti {H : SimpleGraph V} (hHG : H ≤ G) (h : G.IsSeparation A B) :
    H.IsSeparation A B where
  union_eq := h.union_eq
  not_adj := fun a ha b hb hadj ↦ h.not_adj a ha b hb (hHG hadj)

/-- A walk from `A` to `B` passes through the separator `A ∩ B`. -/
theorem IsSeparation.exists_mem_inter_of_walk (h : G.IsSeparation A B) {u v : V}
    (p : G.Walk u v) (hu : u ∈ A) (hv : v ∈ B) : ∃ w ∈ p.support, w ∈ A ∧ w ∈ B := by
  revert hu hv
  induction p with
  | nil =>
    intro hu hv
    exact ⟨_, Walk.start_mem_support _, hu, hv⟩
  | @cons a b c hab p ih =>
    intro hu hv
    by_cases haB : a ∈ B
    · exact ⟨a, Walk.start_mem_support _, hu, haB⟩
    · obtain ⟨w, hw, hwA, hwB⟩ := ih (h.mem_of_adj hu haB hab) hv
      refine ⟨w, ?_, hwA, hwB⟩
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ hw

/-! ## Part 2: `k`-connectivity and Proposition 2.1 -/

variable (G) in
/-- `G - X`, the graph obtained by deleting the vertices of `X`. -/
def deleteVerts (X : Finset V) : SimpleGraph {v : V // v ∉ X} :=
  G.induce {v | v ∉ X}

variable (G) in
/-- `G` is `k`-connected if `|V(G)| ≥ k + 1` and `G - X` is connected for every `X` with
`|X| ≤ k - 1`, i.e. `|X| < k`. -/
def IsKConnected (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ X : Finset V, #X < k → (G.deleteVerts X).Connected

/-- A walk in `G` all of whose vertices lie in `s` is a walk in `G[s]`. -/
theorem reachable_induce_of_walk {s : Set V} {a b : V} (p : G.Walk a b)
    (hp : ∀ z ∈ p.support, z ∈ s) (ha : a ∈ s) (hb : b ∈ s) :
    (G.induce s).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x m y h p ih =>
    have hm : m ∈ s := by
      apply hp m
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ p.start_mem_support
    have h1 : (G.induce s).Adj ⟨x, ha⟩ ⟨m, hm⟩ := h
    exact h1.reachable.trans
      (ih (fun z hz ↦ hp z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz)) hm hb)

/-- Half of Proposition 2.1: a proper separation `(A, B)` disconnects `G - (A ∩ B)`. -/
theorem IsSeparation.not_connected_deleteVerts (h : G.IsSeparation A B) (hp : IsProper A B) :
    ¬ (G.deleteVerts (A ∩ B)).Connected := by
  intro hconn
  unfold deleteVerts at hconn
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hp
  rw [mem_sdiff] at ha hb
  have ha' : a ∉ A ∩ B := fun h' ↦ ha.2 (mem_inter.1 h').2
  have hb' : b ∉ A ∩ B := fun h' ↦ hb.2 (mem_inter.1 h').1
  obtain ⟨q⟩ := hconn.preconnected ⟨a, ha'⟩ ⟨b, hb'⟩
  -- `q` is a walk of `G - (A ∩ B)`; read it as a walk of `G` from `a ∈ A` to `b ∈ B`
  have hq := h.exists_mem_inter_of_walk (q.map (Embedding.induce _).toHom) ha.1 hb.1
  obtain ⟨w, hw, hwA, hwB⟩ := hq
  rw [Walk.support_map, List.mem_map] at hw
  obtain ⟨z, -, rfl⟩ := hw
  exact z.2 (mem_inter.2 ⟨hwA, hwB⟩)

/-- The other half of Proposition 2.1: if `G - X` is not connected, then `G` has a proper
separation `(A, B)` with `A ∩ B ⊆ X`. Here `A = C ∪ X` for the vertex set `C` of a component of
`G - X`, and `B = V(G) \ C`. -/
theorem exists_isSeparation_of_not_connected (X : Finset V) (hX : ∃ v, v ∉ X)
    (h : ¬ (G.deleteVerts X).Connected) :
    ∃ A B : Finset V, G.IsSeparation A B ∧ IsProper A B ∧ A ∩ B ⊆ X := by
  classical
  obtain ⟨v₀, hv₀⟩ := hX
  have : Nonempty {v : V // v ∉ X} := ⟨⟨v₀, hv₀⟩⟩
  have hpre : ¬ (G.deleteVerts X).Preconnected := fun hp ↦ h (Connected.mk hp)
  unfold Preconnected at hpre
  push Not at hpre
  obtain ⟨u, w, huw⟩ := hpre
  -- `C`: the vertices that can be reached from `u` by a walk of `G` avoiding `X`
  set C : Finset V := univ.filter (fun z ↦ ∃ p : G.Walk u.1 z, ∀ t ∈ p.support, t ∉ X) with hC
  have hmemC : ∀ z, z ∈ C ↔ ∃ p : G.Walk u.1 z, ∀ t ∈ p.support, t ∉ X := by
    intro z
    rw [hC, mem_filter]
    simp only [mem_univ, true_and]
  refine ⟨C ∪ X, univ \ C, ⟨?_, ?_⟩, ⟨⟨u.1, ?_⟩, ⟨w.1, ?_⟩⟩, ?_⟩
  · -- `A ∪ B = V(G)`
    rw [eq_univ_iff_forall]
    intro z
    by_cases hz : z ∈ C
    · exact mem_union_left _ (mem_union_left _ hz)
    · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, hz⟩)
  · -- no edge from `A \ B = C` to `B \ A`
    intro a ha b hb hab
    have haC : a ∈ C := by
      by_contra h'
      exact (mem_sdiff.1 ha).2 (mem_sdiff.2 ⟨mem_univ _, h'⟩)
    have hb' := (mem_sdiff.1 hb).2
    rw [mem_union, not_or] at hb'
    obtain ⟨hbC, hbX⟩ := hb'
    apply hbC
    obtain ⟨p, hp⟩ := (hmemC a).1 haC
    refine (hmemC b).2 ⟨p.concat hab, ?_⟩
    intro t ht
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact hp t ht
    · exact hbX
  · -- `u ∈ A \ B`
    have huC : u.1 ∈ C := by
      refine (hmemC _).2 ⟨Walk.nil, fun t ht ↦ ?_⟩
      rw [Walk.support_nil, List.mem_singleton] at ht
      rw [ht]
      exact u.2
    rw [mem_sdiff, mem_sdiff, not_and, not_not]
    exact ⟨mem_union_left _ huC, fun _ ↦ huC⟩
  · -- `w ∈ B \ A`
    have hwC : w.1 ∉ C := by
      intro hw
      obtain ⟨p, hp⟩ := (hmemC _).1 hw
      exact huw (G.reachable_induce_of_walk p hp u.2 w.2)
    rw [mem_sdiff, mem_sdiff, mem_union, not_or]
    exact ⟨⟨mem_univ _, hwC⟩, hwC, w.2⟩
  · -- `A ∩ B ⊆ X`
    intro z hz
    rw [mem_inter, mem_union, mem_sdiff] at hz
    rcases hz with ⟨hzC | hzX, -, hzC'⟩
    · exact absurd hzC hzC'
    · exact hzX

variable (G) in
/-- **Proposition 2.1.** A graph on at least `k + 1` vertices is `k`-connected if and only if
every proper separation has order at least `k`, i.e. there is no proper `(k - 1)`-separation. -/
theorem isKConnected_iff (hV : k < Fintype.card V) :
    G.IsKConnected k ↔ ∀ A B : Finset V, G.IsSeparation A B → IsProper A B → k ≤ #(A ∩ B) := by
  constructor
  · rintro ⟨-, hconn⟩ A B hsep hprop
    by_contra hlt
    push Not at hlt
    exact hsep.not_connected_deleteVerts hprop (hconn _ hlt)
  · intro h
    refine ⟨hV, fun X hX ↦ ?_⟩
    by_contra hnc
    have hex : ∃ v, v ∉ X := by
      by_contra hall
      push Not at hall
      have hsub : (univ : Finset V) ⊆ X := fun v _ ↦ hall v
      have hcard := card_le_card hsub
      rw [card_univ] at hcard
      omega
    obtain ⟨A, B, hsep, hprop, hAB⟩ := exists_isSeparation_of_not_connected X hex hnc
    have h1 := h A B hsep hprop
    have h2 := card_le_card hAB
    omega

variable (G) in
/-- Proposition 2.1 in the words of the notes: for `k ≥ 1`, `G` is `k`-connected if and only if
`G` has no proper `(k - 1)`-separation. -/
theorem isKConnected_iff_no_proper_separation (hk : 1 ≤ k) (hV : k + 1 ≤ Fintype.card V) :
    G.IsKConnected k ↔ ¬ ∃ A B : Finset V, G.IsKSeparation (k - 1) A B ∧ IsProper A B := by
  rw [G.isKConnected_iff (by omega)]
  constructor
  · rintro h ⟨A, B, ⟨hsep, hcard⟩, hprop⟩
    have := h A B hsep hprop
    omega
  · intro h A B hsep hprop
    by_contra hlt
    exact h ⟨A, B, ⟨hsep, by omega⟩, hprop⟩

/-! ## Part 3: `(S, T)`-paths and `κ_G(S, T)` -/

variable (G) in
/-- An `(S, T)`-path: a path whose first vertex lies in `S`, whose last vertex lies in `T`, and
which meets `S` and `T` only in these two vertices. -/
structure STPath (S T : Finset V) where
  first : V
  last : V
  walk : G.Walk first last
  isPath : walk.IsPath
  first_mem : first ∈ S
  last_mem : last ∈ T
  eq_first_of_mem : ∀ v ∈ walk.support, v ∈ S → v = first
  eq_last_of_mem : ∀ v ∈ walk.support, v ∈ T → v = last

namespace STPath

/-- The vertex set of an `(S, T)`-path. -/
def verts (P : G.STPath S T) : Finset V := P.walk.support.toFinset

theorem mem_verts {P : G.STPath S T} {v : V} : v ∈ P.verts ↔ v ∈ P.walk.support :=
  List.mem_toFinset

theorem first_mem_verts (P : G.STPath S T) : P.first ∈ P.verts :=
  mem_verts.2 P.walk.start_mem_support

theorem last_mem_verts (P : G.STPath S T) : P.last ∈ P.verts :=
  mem_verts.2 P.walk.end_mem_support

variable (G) in
/-- The trivial path at a vertex `v ∈ S ∩ T`. -/
def nil {v : V} (hS : v ∈ S) (hT : v ∈ T) : G.STPath S T where
  first := v
  last := v
  walk := Walk.nil
  isPath := Walk.IsPath.nil
  first_mem := hS
  last_mem := hT
  eq_first_of_mem := fun w hw _ ↦ by
    rw [Walk.support_nil, List.mem_singleton] at hw
    exact hw
  eq_last_of_mem := fun w hw _ ↦ by
    rw [Walk.support_nil, List.mem_singleton] at hw
    exact hw

theorem verts_nil {v : V} (hS : v ∈ S) (hT : v ∈ T) : (STPath.nil G hS hT).verts = {v} := by
  simp [verts, nil]

/-- An `(S, T)`-path of a subgraph `H ≤ G` is an `(S, T)`-path of `G`. -/
def mapLe {H : SimpleGraph V} (hHG : H ≤ G) (P : H.STPath S T) : G.STPath S T where
  first := P.first
  last := P.last
  walk := P.walk.mapLe hHG
  isPath := P.isPath.mapLe hHG
  first_mem := P.first_mem
  last_mem := P.last_mem
  eq_first_of_mem := by
    intro v hv hvS
    rw [Walk.support_mapLe_eq_support] at hv
    exact P.eq_first_of_mem v hv hvS
  eq_last_of_mem := by
    intro v hv hvT
    rw [Walk.support_mapLe_eq_support] at hv
    exact P.eq_last_of_mem v hv hvT

theorem support_mapLe {H : SimpleGraph V} (hHG : H ≤ G) (P : H.STPath S T) :
    (P.mapLe hHG).walk.support = P.walk.support :=
  Walk.support_mapLe_eq_support hHG P.walk

theorem verts_mapLe {H : SimpleGraph V} (hHG : H ≤ G) (P : H.STPath S T) :
    (P.mapLe hHG).verts = P.verts := by
  rw [verts, verts, support_mapLe]

/-- Reversing an `(S, T)`-path gives a `(T, S)`-path. -/
def reverse (P : G.STPath S T) : G.STPath T S where
  first := P.last
  last := P.first
  walk := P.walk.reverse
  isPath := P.isPath.reverse
  first_mem := P.last_mem
  last_mem := P.first_mem
  eq_first_of_mem := by
    intro v hv hvT
    rw [Walk.support_reverse, List.mem_reverse] at hv
    exact P.eq_last_of_mem v hv hvT
  eq_last_of_mem := by
    intro v hv hvS
    rw [Walk.support_reverse, List.mem_reverse] at hv
    exact P.eq_first_of_mem v hv hvS

theorem verts_reverse (P : G.STPath S T) : P.reverse.verts = P.verts := by
  simp [verts, reverse]

end STPath

variable (G) in
/-- `G` has `k` (pairwise vertex-)disjoint `(S, T)`-paths. -/
def HasDisjointPaths (k : ℕ) (S T : Finset V) : Prop :=
  ∃ P : Fin k → G.STPath S T, ∀ i j, i ≠ j → Disjoint (P i).verts (P j).verts

theorem HasDisjointPaths.of_le (hkn : k ≤ n) (h : G.HasDisjointPaths n S T) :
    G.HasDisjointPaths k S T := by
  obtain ⟨P, hP⟩ := h
  refine ⟨fun i ↦ P (Fin.castLE hkn i), fun i j hij ↦ hP _ _ ?_⟩
  intro h
  exact hij (Fin.castLE_injective hkn h)

theorem HasDisjointPaths.mono {H : SimpleGraph V} (hHG : H ≤ G) (h : H.HasDisjointPaths k S T) :
    G.HasDisjointPaths k S T := by
  obtain ⟨P, hP⟩ := h
  refine ⟨fun i ↦ (P i).mapLe hHG, fun i j hij ↦ ?_⟩
  rw [STPath.verts_mapLe, STPath.verts_mapLe]
  exact hP i j hij

theorem HasDisjointPaths.symm (h : G.HasDisjointPaths k S T) : G.HasDisjointPaths k T S := by
  obtain ⟨P, hP⟩ := h
  refine ⟨fun i ↦ (P i).reverse, fun i j hij ↦ ?_⟩
  rw [STPath.verts_reverse, STPath.verts_reverse]
  exact hP i j hij

variable (G) in
/-- The trivial paths at the vertices of `S ∩ T` are `#(S ∩ T)` disjoint `(S, T)`-paths. -/
theorem hasDisjointPaths_inter (S T : Finset V) : G.HasDisjointPaths #(S ∩ T) S T := by
  let e := (S ∩ T).equivFin
  refine ⟨fun i ↦ STPath.nil G (mem_inter.1 (e.symm i).2).1 (mem_inter.1 (e.symm i).2).2,
    fun i j hij ↦ ?_⟩
  rw [STPath.verts_nil, STPath.verts_nil, disjoint_singleton]
  intro h
  apply hij
  apply e.symm.injective
  exact Subtype.ext h

variable (G) in
/-- The orders of the separations `(A, B)` with `S ⊆ A` and `T ⊆ B`. -/
def sepOrders (S T : Finset V) : Set ℕ :=
  {n | ∃ A B : Finset V, G.IsSeparation A B ∧ S ⊆ A ∧ T ⊆ B ∧ #(A ∩ B) = n}

variable (G) in
/-- `κ_G(S, T)`: the minimum order of a separation `(A, B)` of `G` with `S ⊆ A` and `T ⊆ B`. -/
noncomputable def kappa (S T : Finset V) : ℕ := sInf (G.sepOrders S T)

variable (G) in
theorem sepOrders_nonempty (S T : Finset V) : (G.sepOrders S T).Nonempty :=
  ⟨_, univ, univ, G.isSeparation_univ_left univ, subset_univ S, subset_univ T, rfl⟩

theorem kappa_le (h : G.IsSeparation A B) (hS : S ⊆ A) (hT : T ⊆ B) :
    G.kappa S T ≤ #(A ∩ B) :=
  Nat.sInf_le ⟨A, B, h, hS, hT, rfl⟩

variable (G) in
theorem exists_isSeparation_card_eq_kappa (S T : Finset V) :
    ∃ A B : Finset V, G.IsSeparation A B ∧ S ⊆ A ∧ T ⊆ B ∧ #(A ∩ B) = G.kappa S T :=
  Nat.sInf_mem (G.sepOrders_nonempty S T)

theorem le_kappa (h : ∀ A B : Finset V, G.IsSeparation A B → S ⊆ A → T ⊆ B → k ≤ #(A ∩ B)) :
    k ≤ G.kappa S T := by
  obtain ⟨A, B, hsep, hS, hT, hk⟩ := G.exists_isSeparation_card_eq_kappa S T
  rw [← hk]
  exact h A B hsep hS hT

variable (G) in
theorem kappa_comm (S T : Finset V) : G.kappa S T = G.kappa T S := by
  have key : ∀ S T : Finset V, G.kappa S T ≤ G.kappa T S := by
    intro S T
    obtain ⟨A, B, hsep, hTA, hSB, h⟩ := G.exists_isSeparation_card_eq_kappa T S
    rw [← h, inter_comm]
    exact kappa_le hsep.symm hSB hTA
  exact le_antisymm (key S T) (key T S)

variable (G) in
theorem kappa_le_card_left (S T : Finset V) : G.kappa S T ≤ #S := by
  have h := kappa_le (G.isSeparation_univ_right S) (subset_refl S) (subset_univ T)
  rwa [inter_univ] at h

variable (G) in
theorem kappa_le_card_right (S T : Finset V) : G.kappa S T ≤ #T := by
  have h := kappa_le (G.isSeparation_univ_left T) (subset_univ S) (subset_refl T)
  rwa [univ_inter] at h

variable (G) in
theorem card_inter_le_kappa (S T : Finset V) : #(S ∩ T) ≤ G.kappa S T :=
  le_kappa fun A B _ hS hT ↦ card_le_card (inter_subset_inter hS hT)

/-- Deleting edges can only decrease `κ`. -/
theorem kappa_anti {H : SimpleGraph V} (hHG : H ≤ G) (S T : Finset V) :
    H.kappa S T ≤ G.kappa S T := by
  obtain ⟨A, B, hsep, hS, hT, h⟩ := G.exists_isSeparation_card_eq_kappa S T
  rw [← h]
  exact kappa_le (hsep.anti hHG) hS hT

/-- **The easy direction of Menger's theorem.** `k` disjoint `(S, T)`-paths each meet the
separator of any separation `(A, B)` with `S ⊆ A`, `T ⊆ B`, in distinct vertices. -/
theorem le_card_inter_of_hasDisjointPaths (hsep : G.IsSeparation A B) (hS : S ⊆ A) (hT : T ⊆ B)
    (h : G.HasDisjointPaths k S T) : k ≤ #(A ∩ B) := by
  obtain ⟨P, hP⟩ := h
  choose w hw hwA hwB using fun i ↦
    hsep.exists_mem_inter_of_walk (P i).walk (hS (P i).first_mem) (hT (P i).last_mem)
  have hinj : Function.Injective w := by
    intro i j hij
    by_contra hne
    have hd := Finset.disjoint_left.1 (hP i j hne)
    apply hd (STPath.mem_verts.2 (hw i))
    rw [STPath.mem_verts, hij]
    exact hw j
  calc k = #(univ : Finset (Fin k)) := by simp
    _ ≤ #(A ∩ B) :=
      card_le_card_of_injOn w (fun i _ ↦ mem_coe.2 (mem_inter.2 ⟨hwA i, hwB i⟩)) hinj.injOn

theorem le_kappa_of_hasDisjointPaths (h : G.HasDisjointPaths k S T) : k ≤ G.kappa S T :=
  le_kappa fun A B hsep hS hT ↦ le_card_inter_of_hasDisjointPaths hsep hS hT h

/-! ## Part 4: induced subgraphs on `V`, and edge counts -/

variable (G) in
/-- `G[A]`, viewed as a graph on the vertex set `V`: the edges of `G` with both ends in `A`.
Vertices outside `A` are isolated. -/
def restrict (A : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ A ∧ b ∈ A
  symm := ⟨fun a b ⟨h, ha, hb⟩ ↦ ⟨h.symm, hb, ha⟩⟩
  loopless := ⟨fun a ⟨h, _, _⟩ ↦ G.irrefl h⟩

theorem restrict_adj {a b : V} : (G.restrict A).Adj a b ↔ G.Adj a b ∧ a ∈ A ∧ b ∈ A := Iff.rfl

variable (G) in
theorem restrict_le (A : Finset V) : G.restrict A ≤ G := fun _ _ h ↦ h.1

/-- A walk of `G[A]` starting in `A` stays in `A`. -/
theorem mem_of_mem_support_restrict {u v w : V} {p : (G.restrict A).Walk u v} (hu : u ∈ A)
    (hw : w ∈ p.support) : w ∈ A := by
  induction p with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hw
    rw [hw]
    exact hu
  | @cons a b c hab p ih =>
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hu
    · exact ih hab.2.2 hw

theorem ncard_edgeSet_restrict_lt (hxy : G.Adj x y) (hy : y ∉ A) :
    (G.restrict A).edgeSet.ncard < G.edgeSet.ncard := by
  refine Set.ncard_lt_ncard ⟨edgeSet_mono (G.restrict_le A), fun h ↦ ?_⟩ (Set.toFinite _)
  have h1 := h ((mem_edgeSet G).2 hxy)
  rw [mem_edgeSet] at h1
  exact hy h1.2.2

theorem ncard_edgeSet_deleteEdges_lt {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).edgeSet.ncard < G.edgeSet.ncard := by
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  rw [edgeSet_deleteEdges]
  refine ⟨Set.sdiff_subset, fun h ↦ ?_⟩
  have h1 := h he
  rw [Set.mem_sdiff, Set.mem_singleton_iff] at h1
  exact h1.2 rfl

/-! ## Part 5: Menger's theorem -/

/-- The key claim of the proof: `(A', B')` is a separation of `G - xy` with `S ⊆ A'`, `T ⊆ B'`,
`x ∈ A' \ B'`, `y ∈ B' \ A'`, and every separation of `G` separating `S` from `T` has order at
least `k`. Then, with `X = A' ∩ (B' ∪ {x})`, every separation of `G[A']` separating `S` from `X`
has order at least `k` as well: `κ_{G[A']}(S, X) ≥ k`. -/
theorem le_kappa_restrict {A' B' : Finset V}
    (hsep : (G.deleteEdges {s(x, y)}).IsSeparation A' B')
    (hS : S ⊆ A') (hT : T ⊆ B') (hxA : x ∈ A') (hxB : x ∉ B') (hyB : y ∈ B') (hyA : y ∉ A')
    (hk : ∀ A B : Finset V, G.IsSeparation A B → S ⊆ A → T ⊆ B → k ≤ #(A ∩ B)) :
    k ≤ (G.restrict A').kappa S (A' ∩ insert x B') := by
  -- `(A', B' ∪ {x})` is a separation of `G`
  have hsep1 : G.IsSeparation A' (insert x B') := by
    refine ⟨?_, ?_⟩
    · rw [eq_univ_iff_forall]
      intro v
      rcases hsep.mem_or_mem v with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_insert_of_mem h)
    · intro a ha b hb hab
      rw [mem_sdiff, mem_insert, not_or] at ha
      rw [mem_sdiff, mem_insert] at hb
      obtain ⟨haA, hax, haB⟩ := ha
      obtain ⟨hb, hbA⟩ := hb
      rcases hb with rfl | hbB
      · exact hbA hxA
      · apply hsep.not_adj a (mem_sdiff.2 ⟨haA, haB⟩) b (mem_sdiff.2 ⟨hbB, hbA⟩)
        rw [deleteEdges_adj]
        refine ⟨hab, ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hax rfl
        · exact hyA haA
  apply le_kappa
  intro C D hCD hSC hXD
  -- `(C ∩ A', D ∪ B' ∪ {x})` is a separation of `G` with `S` on the left and `T` on the right
  have hsep2 : G.IsSeparation (C ∩ A') (D ∪ insert x B') := by
    refine ⟨?_, ?_⟩
    · rw [eq_univ_iff_forall]
      intro v
      by_cases hv : v ∈ insert x B'
      · exact mem_union_right _ (mem_union_right _ hv)
      · have hvA : v ∈ A' := (hsep1.mem_or_mem v).resolve_right hv
        rcases hCD.mem_or_mem v with h | h
        · exact mem_union_left _ (mem_inter.2 ⟨h, hvA⟩)
        · exact mem_union_right _ (mem_union_left _ h)
    · intro a ha b hb hab
      rw [mem_sdiff, mem_inter, mem_union, not_or] at ha
      obtain ⟨⟨haC, haA⟩, haD, haB1⟩ := ha
      rw [mem_sdiff, mem_union, mem_inter, not_and] at hb
      obtain ⟨hb, hbCA⟩ := hb
      have hbA : b ∈ A' := hsep1.mem_of_adj haA haB1 hab
      have hbD : b ∈ D := by
        rcases hb with hbD | hbB1
        · exact hbD
        · exact hXD (mem_inter.2 ⟨hbA, hbB1⟩)
      have hbC : b ∉ C := fun hbC ↦ hbCA hbC hbA
      exact hCD.not_adj a (mem_sdiff.2 ⟨haC, haD⟩) b (mem_sdiff.2 ⟨hbD, hbC⟩) ⟨hab, haA, hbA⟩
  have h1 := hk _ _ hsep2 (fun v hv ↦ mem_inter.2 ⟨hSC hv, hS hv⟩)
    (fun v hv ↦ mem_union_right _ (mem_insert_of_mem (hT hv)))
  refine le_trans h1 (card_le_card ?_)
  intro v hv
  simp only [mem_inter, mem_union] at hv
  obtain ⟨⟨hvC, hvA⟩, hvD | hvB1⟩ := hv
  · exact mem_inter.2 ⟨hvC, hvD⟩
  · exact mem_inter.2 ⟨hvC, hXD (mem_inter.2 ⟨hvA, hvB1⟩)⟩

namespace STPath

/-- Gluing an `(S, X)`-path `P` and a `(Y, T)`-path `Q` along a short connector `c` from `P.last`
to `Q.first` (in the proof of Menger's theorem, `c` is trivial or a single edge). The hypotheses
say that `P` and `Q` meet at most in the junction, that `Q` does not meet `S` (except at the
junction when `P` is trivial), and that `P` does not meet `T` (except symmetrically). -/
def glue (P : G.STPath S X) (Q : G.STPath Y T) (c : G.Walk P.last Q.first) (hc : c.IsPath)
    (hcs : ∀ v ∈ c.support, v = P.last ∨ v = Q.first)
    (h1 : ∀ v ∈ P.walk.support, v ∈ Q.walk.support → v = P.last ∧ v = Q.first)
    (h2 : ∀ v ∈ Q.walk.support, v ∈ S → v = P.first)
    (h3 : ∀ v ∈ P.walk.support, v ∈ T → v = Q.last) : G.STPath S T where
  first := P.first
  last := Q.last
  walk := P.walk.append (c.append Q.walk)
  isPath := by
    have hPn := P.isPath.support_nodup
    have hQn := Q.isPath.support_nodup
    have hcn := hc.support_nodup
    have hcl : P.last ∉ c.support.tail := by
      rw [← Walk.cons_tail_support c, List.nodup_cons] at hcn
      exact hcn.1
    have hQf : Q.first ∉ Q.walk.support.tail := by
      have h := hQn
      rw [← Walk.cons_tail_support Q.walk, List.nodup_cons] at h
      exact h.1
    have hct : ∀ v ∈ c.support.tail, v = Q.first := by
      intro v hv
      rcases hcs v (List.mem_of_mem_tail hv) with h | h
      · rw [h] at hv
        exact absurd hv hcl
      · exact h
    rw [Walk.isPath_def, Walk.support_append, Walk.tail_support_append, List.nodup_append]
    refine ⟨hPn, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hcn.sublist (List.tail_sublist _), hQn.sublist (List.tail_sublist _), ?_⟩
      intro a ha b hb hab
      rw [← hab] at hb
      rw [hct a ha] at hb
      exact hQf hb
    · intro a ha b hb hab
      rw [← hab, List.mem_append] at hb
      rcases hb with hb | hb
      · have haQ := hct a hb
        have h := h1 a ha (by rw [haQ]; exact Q.walk.start_mem_support)
        rw [h.1] at hb
        exact hcl hb
      · have h := h1 a ha (List.mem_of_mem_tail hb)
        rw [h.2] at hb
        exact hQf hb
  first_mem := P.first_mem
  last_mem := Q.last_mem
  eq_first_of_mem := by
    intro v hv hvS
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv | hv
    · exact P.eq_first_of_mem v hv hvS
    · rcases hcs v hv with rfl | rfl
      · exact P.eq_first_of_mem _ P.walk.end_mem_support hvS
      · exact h2 _ Q.walk.start_mem_support hvS
    · exact h2 v hv hvS
  eq_last_of_mem := by
    intro v hv hvT
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv | hv
    · exact h3 v hv hvT
    · rcases hcs v hv with rfl | rfl
      · exact h3 _ P.walk.end_mem_support hvT
      · exact Q.eq_last_of_mem _ Q.walk.start_mem_support hvT
    · exact Q.eq_last_of_mem v hv hvT

theorem mem_support_glue {P : G.STPath S X} {Q : G.STPath Y T} {c : G.Walk P.last Q.first}
    {hc : c.IsPath} {hcs : ∀ v ∈ c.support, v = P.last ∨ v = Q.first}
    {h1 : ∀ v ∈ P.walk.support, v ∈ Q.walk.support → v = P.last ∧ v = Q.first}
    {h2 : ∀ v ∈ Q.walk.support, v ∈ S → v = P.first}
    {h3 : ∀ v ∈ P.walk.support, v ∈ T → v = Q.last} {v : V} :
    v ∈ (P.glue Q c hc hcs h1 h2 h3).walk.support ↔ v ∈ P.walk.support ∨ v ∈ Q.walk.support := by
  show v ∈ (P.walk.append (c.append Q.walk)).support ↔ _
  rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · rcases hcs v h with rfl | rfl
      · exact Or.inl P.walk.end_mem_support
      · exact Or.inr Q.walk.start_mem_support
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

end STPath

/-- The map `X → Y` of the gluing step, where `X = A' ∩ (B' ∪ {x})` and `Y = B' ∩ (A' ∪ {y})`:
it sends `x` to `y` and fixes every other vertex (which lies in `A' ∩ B' ⊆ Y`). -/
def glueMap (A' B' : Finset V) (x y : V) (hyB : y ∈ B') (z : ↥(A' ∩ insert x B')) :
    ↥(B' ∩ insert y A') :=
  if h : z.1 = x then ⟨y, mem_inter.2 ⟨hyB, mem_insert_self _ _⟩⟩
  else ⟨z.1, mem_inter.2 ⟨(mem_insert.1 (mem_inter.1 z.2).2).resolve_left h,
    mem_insert_of_mem (mem_inter.1 z.2).1⟩⟩

theorem glueMap_val_of_eq {A' B' : Finset V} {hyB : y ∈ B'} {z : ↥(A' ∩ insert x B')}
    (h : z.1 = x) : (glueMap A' B' x y hyB z).1 = y := by
  unfold glueMap
  simp [h]

theorem glueMap_val_of_ne {A' B' : Finset V} {hyB : y ∈ B'} {z : ↥(A' ∩ insert x B')}
    (h : z.1 ≠ x) : (glueMap A' B' x y hyB z).1 = z.1 := by
  unfold glueMap
  simp [h]

theorem glueMap_injective {A' B' : Finset V} (hyB : y ∈ B') (hyA : y ∉ A') :
    Function.Injective (glueMap A' B' x y hyB) := by
  intro z w hzw
  have hzw' := congrArg Subtype.val hzw
  apply Subtype.ext
  by_cases hz : z.1 = x <;> by_cases hw : w.1 = x
  · rw [hz, hw]
  · rw [glueMap_val_of_eq hz, glueMap_val_of_ne hw] at hzw'
    have hwA := (mem_inter.1 w.2).1
    rw [← hzw'] at hwA
    exact absurd hwA hyA
  · rw [glueMap_val_of_ne hz, glueMap_val_of_eq hw] at hzw'
    have hzA := (mem_inter.1 z.2).1
    rw [hzw'] at hzA
    exact absurd hzA hyA
  · rw [glueMap_val_of_ne hz, glueMap_val_of_ne hw] at hzw'
    exact hzw'

variable (G) in
/-- The connector of the gluing step: the edge `xy` if `z = x`, and the trivial walk otherwise. -/
def glueConn {A' B' : Finset V} (hxy : G.Adj x y) (hyB : y ∈ B') (z : ↥(A' ∩ insert x B')) :
    G.Walk z.1 (glueMap A' B' x y hyB z).1 :=
  if h : z.1 = x then (Walk.cons hxy Walk.nil).copy h.symm (glueMap_val_of_eq h).symm
  else Walk.nil.copy rfl (glueMap_val_of_ne h).symm

theorem glueConn_isPath {A' B' : Finset V} (hxy : G.Adj x y) (hyB : y ∈ B')
    (z : ↥(A' ∩ insert x B')) : (G.glueConn hxy hyB z).IsPath := by
  unfold glueConn
  split_ifs with h
  · rw [Walk.isPath_copy, Walk.cons_isPath_iff]
    refine ⟨Walk.IsPath.nil, ?_⟩
    rw [Walk.support_nil, List.mem_singleton]
    exact hxy.ne
  · rw [Walk.isPath_copy]
    exact Walk.IsPath.nil

theorem eq_of_mem_support_glueConn {A' B' : Finset V} {hxy : G.Adj x y} {hyB : y ∈ B'}
    {z : ↥(A' ∩ insert x B')} {v : V} (hv : v ∈ (G.glueConn hxy hyB z).support) :
    v = z.1 ∨ v = (glueMap A' B' x y hyB z).1 := by
  unfold glueConn at hv
  split_ifs at hv with h
  · rw [Walk.support_copy, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.mem_singleton] at hv
    rw [h, glueMap_val_of_eq h]
    exact hv
  · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hv
    exact Or.inl hv

/-- **The gluing step** of the proof of Menger's theorem. Let `x ∈ A' \ B'` and `y ∈ B' \ A'` be
adjacent, `S ⊆ A'`, `T ⊆ B'`, and put `X = A' ∩ (B' ∪ {x})`, `Y = B' ∩ (A' ∪ {y})`, both of size
at most `k`. Given `k` disjoint `(S, X)`-paths inside `A'` and `k` disjoint `(Y, T)`-paths inside
`B'`, concatenating them (through the common vertices `A' ∩ B'`, and through the edge `xy`) gives
`k` disjoint `(S, T)`-paths. -/
theorem hasDisjointPaths_of_glue {A' B' : Finset V}
    (hxy : G.Adj x y) (hxA : x ∈ A') (hxB : x ∉ B') (hyB : y ∈ B') (hyA : y ∉ A')
    (hS : S ⊆ A') (hT : T ⊆ B')
    (hXk : #(A' ∩ insert x B') ≤ k) (hYk : #(B' ∩ insert y A') ≤ k)
    (P : Fin k → G.STPath S (A' ∩ insert x B'))
    (hPd : ∀ i j, i ≠ j → Disjoint (P i).verts (P j).verts)
    (hPA : ∀ i, ∀ v ∈ (P i).walk.support, v ∈ A')
    (Q : Fin k → G.STPath (B' ∩ insert y A') T)
    (hQd : ∀ i j, i ≠ j → Disjoint (Q i).verts (Q j).verts)
    (hQB : ∀ j, ∀ v ∈ (Q j).walk.support, v ∈ B') :
    G.HasDisjointPaths k S T := by
  have hZX : ∀ v, v ∈ A' → v ∈ B' → v ∈ A' ∩ insert x B' :=
    fun v ha hb ↦ mem_inter.2 ⟨ha, mem_insert_of_mem hb⟩
  have hZY : ∀ v, v ∈ A' → v ∈ B' → v ∈ B' ∩ insert y A' :=
    fun v ha hb ↦ mem_inter.2 ⟨hb, mem_insert_of_mem ha⟩
  -- a vertex of `P i` in `X` is its last vertex; a vertex of `Q j` in `Y` is its first vertex
  have hPX : ∀ i, ∀ v ∈ (P i).walk.support, v ∈ A' → v ∈ B' → v = (P i).last :=
    fun i v hv hvA hvB ↦ (P i).eq_last_of_mem v hv (hZX v hvA hvB)
  have hQY : ∀ j, ∀ v ∈ (Q j).walk.support, v ∈ A' → v ∈ B' → v = (Q j).first :=
    fun j v hv hvA hvB ↦ (Q j).eq_first_of_mem v hv (hZY v hvA hvB)
  -- the last vertices of the `P i` are distinct; the first vertices of the `Q j` exhaust `Y`
  let f : Fin k → ↥(A' ∩ insert x B') := fun i ↦ ⟨(P i).last, (P i).last_mem⟩
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hd := Finset.disjoint_left.1 (hPd i j hne)
    apply hd (P i).last_mem_verts
    rw [STPath.mem_verts]
    have h : (P i).last = (P j).last := congrArg Subtype.val hij
    rw [h]
    exact (P j).walk.end_mem_support
  let g : Fin k → ↥(B' ∩ insert y A') := fun j ↦ ⟨(Q j).first, (Q j).first_mem⟩
  have hg : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hd := Finset.disjoint_left.1 (hQd i j hne)
    apply hd (Q i).first_mem_verts
    rw [STPath.mem_verts]
    have h : (Q i).first = (Q j).first := congrArg Subtype.val hij
    rw [h]
    exact (Q j).walk.start_mem_support
  have hgbij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hg, ?_⟩
    have h := Fintype.card_le_of_injective g hg
    rw [Fintype.card_fin, Fintype.card_coe] at h ⊢
    omega
  let e : Fin k ≃ ↥(B' ∩ insert y A') := Equiv.ofBijective g hgbij
  -- the partner `j i` of `i`: the `Q`-path starting at the image of `(P i).last`
  let j : Fin k → Fin k := fun i ↦ e.symm (glueMap A' B' x y hyB (f i))
  have hj : ∀ i, (Q (j i)).first = (glueMap A' B' x y hyB (f i)).1 := by
    intro i
    show (g (j i)).1 = _
    rw [show g (j i) = e (j i) from rfl, Equiv.apply_symm_apply]
  have hjinj : Function.Injective j :=
    e.symm.injective.comp ((glueMap_injective hyB hyA).comp hf)
  have hfi : ∀ i, (f i).1 = (P i).last := fun i ↦ rfl
  -- the hypotheses of `STPath.glue`
  have hc1 : ∀ i, ∀ v ∈ (P i).walk.support, v ∈ (Q (j i)).walk.support →
      v = (P i).last ∧ v = (Q (j i)).first := by
    intro i v hvP hvQ
    have hvA := hPA i v hvP
    have hvB := hQB (j i) v hvQ
    exact ⟨hPX i v hvP hvA hvB, hQY (j i) v hvQ hvA hvB⟩
  have hc2 : ∀ i, ∀ v ∈ (Q (j i)).walk.support, v ∈ S → v = (P i).first := by
    intro i v hvQ hvS
    have hvA := hS hvS
    have hvB := hQB (j i) v hvQ
    have hv1 : v = (Q (j i)).first := hQY (j i) v hvQ hvA hvB
    rw [hj i] at hv1
    by_cases hfx : (f i).1 = x
    · rw [glueMap_val_of_eq hfx] at hv1
      rw [hv1] at hvA
      exact absurd hvA hyA
    · rw [glueMap_val_of_ne hfx, hfi] at hv1
      rw [hv1] at hvS ⊢
      exact (P i).eq_first_of_mem _ (P i).walk.end_mem_support hvS
  have hc3 : ∀ i, ∀ v ∈ (P i).walk.support, v ∈ T → v = (Q (j i)).last := by
    intro i v hvP hvT
    have hvA := hPA i v hvP
    have hvB := hT hvT
    have hv1 : v = (P i).last := hPX i v hvP hvA hvB
    have hfx : (f i).1 ≠ x := by
      rw [hfi, ← hv1]
      intro h
      rw [h] at hvB
      exact hxB hvB
    have hQf : (Q (j i)).first = v := by
      rw [hj i, glueMap_val_of_ne hfx, hfi, hv1]
    rw [← hQf] at hvT ⊢
    exact (Q (j i)).eq_last_of_mem _ (Q (j i)).walk.start_mem_support hvT
  have hcs : ∀ i, ∀ v ∈ ((G.glueConn hxy hyB (f i)).copy rfl (hj i).symm).support,
      v = (P i).last ∨ v = (Q (j i)).first := by
    intro i v hv
    rw [Walk.support_copy] at hv
    rcases eq_of_mem_support_glueConn hv with h | h
    · exact Or.inl h
    · right
      rw [hj i]
      exact h
  have hcp : ∀ i, ((G.glueConn hxy hyB (f i)).copy rfl (hj i).symm).IsPath := by
    intro i
    rw [Walk.isPath_copy]
    exact glueConn_isPath hxy hyB (f i)
  -- the glued paths
  let R : Fin k → G.STPath S T := fun i ↦
    (P i).glue (Q (j i)) ((G.glueConn hxy hyB (f i)).copy rfl (hj i).symm) (hcp i) (hcs i)
      (hc1 i) (hc2 i) (hc3 i)
  refine ⟨R, ?_⟩
  -- a vertex of `P i` and of `Q (j i')` forces `i = i'`
  have cross : ∀ i i', i ≠ i' → ∀ v, v ∈ (P i).walk.support → v ∈ (Q (j i')).walk.support →
      False := by
    intro i i' hne v hvP hvQ
    have hvA := hPA i v hvP
    have hvB := hQB (j i') v hvQ
    have h1 : v = (P i).last := hPX i v hvP hvA hvB
    have h2 : v = (Q (j i')).first := hQY (j i') v hvQ hvA hvB
    rw [hj i'] at h2
    by_cases hfx : (f i').1 = x
    · rw [glueMap_val_of_eq hfx] at h2
      rw [h2] at hvA
      exact hyA hvA
    · rw [glueMap_val_of_ne hfx] at h2
      apply hne
      apply hf
      apply Subtype.ext
      rw [hfi, ← h1, ← h2]
  intro i i' hne
  rw [Finset.disjoint_left]
  intro v hv hv'
  rw [STPath.mem_verts, STPath.mem_support_glue] at hv hv'
  rcases hv with hv | hv <;> rcases hv' with hv' | hv'
  · exact Finset.disjoint_left.1 (hPd i i' hne) (STPath.mem_verts.2 hv) (STPath.mem_verts.2 hv')
  · exact cross i i' hne v hv hv'
  · exact cross i' i (Ne.symm hne) v hv' hv
  · exact Finset.disjoint_left.1 (hQd (j i) (j i') (fun h ↦ hne (hjinj h)))
      (STPath.mem_verts.2 hv) (STPath.mem_verts.2 hv')

/-- Menger's theorem, by strong induction on the number of edges. The statement is quantified
over all graphs on the vertex set `V`, so that it can be applied to `G - e`, `G[A']` and `G[B']`. -/
theorem menger_aux (n : ℕ) : ∀ (G : SimpleGraph V), G.edgeSet.ncard = n →
    ∀ S T : Finset V, G.HasDisjointPaths (G.kappa S T) S T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn S T
  by_cases hbot : G = ⊥
  · -- **no edges**: the trivial paths at the vertices of `S ∩ T` suffice, since
    -- `κ(S, T) ≤ |S ∩ T|` by the separation `(S, Sᶜ ∪ T)`.
    subst hbot
    apply HasDisjointPaths.of_le _ (hasDisjointPaths_inter ⊥ S T)
    have hsep : (⊥ : SimpleGraph V).IsSeparation S (Sᶜ ∪ T) := by
      refine ⟨?_, fun a _ b _ h ↦ (bot_adj a b).1 h⟩
      rw [← union_assoc, union_compl]
      exact eq_univ_iff_forall.2 fun v ↦ mem_union_left _ (mem_univ v)
    have h := kappa_le hsep (subset_refl S) subset_union_right
    rwa [inter_union_distrib_left, inter_compl, empty_union] at h
  · -- **an edge `e = xy` exists**
    obtain ⟨e, he⟩ := edgeSet_nonempty.2 hbot
    set k := G.kappa S T with hk
    have hlt := ncard_edgeSet_deleteEdges_lt he
    rw [hn] at hlt
    have ihe := ih _ hlt (G.deleteEdges {e}) rfl S T
    by_cases hke : k ≤ (G.deleteEdges {e}).kappa S T
    · -- `κ_{G - e}(S, T) ≥ k`: the `k` disjoint paths of `G - e` are paths of `G`
      exact (ihe.of_le hke).mono (deleteEdges_le _)
    · -- `κ_{G - e}(S, T) < k`: a separation `(A', B')` of `G - e` of order `< k`
      push Not at hke
      obtain ⟨A', B', hsep', hS, hT, hcard⟩ :=
        (G.deleteEdges {e}).exists_isSeparation_card_eq_kappa S T
      rw [← hcard] at hke
      have hk' : ∀ A B : Finset V, G.IsSeparation A B → S ⊆ A → T ⊆ B → k ≤ #(A ∩ B) :=
        fun A B h hSA hTB ↦ kappa_le h hSA hTB
      -- `(A', B')` is not a separation of `G`, so `e` joins `A' \ B'` to `B' \ A'`
      have hnot : ¬ G.IsSeparation A' B' := fun h ↦ by
        have := hk' A' B' h hS hT
        omega
      have hedge : ∃ a ∈ A' \ B', ∃ b ∈ B' \ A', G.Adj a b := by
        by_contra hcon
        push Not at hcon
        exact hnot ⟨hsep'.union_eq, hcon⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := hedge
      have hexy : e = s(x, y) := by
        by_contra hne
        apply hsep'.not_adj x hx y hy
        rw [deleteEdges_adj]
        exact ⟨hxy, fun h ↦ hne (Set.mem_singleton_iff.1 h).symm⟩
      subst hexy
      rw [mem_sdiff] at hx hy
      obtain ⟨hxA, hxB⟩ := hx
      obtain ⟨hyB, hyA⟩ := hy
      -- Claim: `κ_{G[A']}(S, X) ≥ k` and `κ_{G[B']}(Y, T) ≥ k`
      have h1 := le_kappa_restrict hsep' hS hT hxA hxB hyB hyA hk'
      have hsep'' : (G.deleteEdges {s(y, x)}).IsSeparation B' A' := by
        rw [Sym2.eq_swap]
        exact hsep'.symm
      have hk'' : ∀ A B : Finset V, G.IsSeparation A B → T ⊆ A → S ⊆ B → k ≤ #(A ∩ B) :=
        fun A B h hTA hSB ↦ by rw [inter_comm]; exact hk' B A h.symm hSB hTA
      have h2 := le_kappa_restrict hsep'' hT hS hyB hyA hxA hxB hk''
      rw [kappa_comm] at h2
      -- the induction hypothesis for `G[A']` and `G[B']`, which have fewer edges than `G`
      have hltA := ncard_edgeSet_restrict_lt (A := A') hxy hyA
      have hltB := ncard_edgeSet_restrict_lt (A := B') hxy.symm hxB
      rw [hn] at hltA hltB
      obtain ⟨P, hPd⟩ := (ih _ hltA (G.restrict A') rfl S (A' ∩ insert x B')).of_le h1
      obtain ⟨Q, hQd⟩ := (ih _ hltB (G.restrict B') rfl (B' ∩ insert y A') T).of_le h2
      -- `|X|, |Y| ≤ |A' ∩ B'| + 1 ≤ k`
      have hXk : #(A' ∩ insert x B') ≤ k := by
        calc #(A' ∩ insert x B') ≤ #(insert x (A' ∩ B')) := by
              apply card_le_card
              intro v hv
              simp only [mem_inter, mem_insert] at hv ⊢
              tauto
          _ ≤ #(A' ∩ B') + 1 := card_insert_le _ _
          _ ≤ k := by omega
      have hYk : #(B' ∩ insert y A') ≤ k := by
        calc #(B' ∩ insert y A') ≤ #(insert y (A' ∩ B')) := by
              apply card_le_card
              intro v hv
              simp only [mem_inter, mem_insert] at hv ⊢
              tauto
          _ ≤ #(A' ∩ B') + 1 := card_insert_le _ _
          _ ≤ k := by omega
      -- glue the two families of paths
      refine hasDisjointPaths_of_glue hxy hxA hxB hyB hyA hS hT hXk hYk
        (fun i ↦ (P i).mapLe (G.restrict_le A')) ?_ ?_
        (fun j ↦ (Q j).mapLe (G.restrict_le B')) ?_ ?_
      · intro i j hij
        rw [STPath.verts_mapLe, STPath.verts_mapLe]
        exact hPd i j hij
      · intro i v hv
        rw [STPath.support_mapLe] at hv
        exact mem_of_mem_support_restrict (hS (P i).first_mem) hv
      · intro i j hij
        rw [STPath.verts_mapLe, STPath.verts_mapLe]
        exact hQd i j hij
      · intro j v hv
        rw [STPath.support_mapLe] at hv
        exact mem_of_mem_support_restrict (mem_inter.1 (Q j).first_mem).1 hv

variable (G) in
/-- **Menger's Theorem.** For any graph `G` and `S, T ⊆ V(G)` there are `κ_G(S, T)` disjoint
`(S, T)`-paths in `G`. -/
theorem menger (S T : Finset V) : G.HasDisjointPaths (G.kappa S T) S T :=
  menger_aux _ G rfl S T

variable (G) in
/-- Menger's theorem, spelled out: the maximum number of disjoint `(S, T)`-paths is exactly
`κ_G(S, T)`. -/
theorem hasDisjointPaths_iff (S T : Finset V) : G.HasDisjointPaths k S T ↔ k ≤ G.kappa S T :=
  ⟨le_kappa_of_hasDisjointPaths, fun h ↦ (G.menger S T).of_le h⟩

/-- In a `k`-connected graph, any two vertex sets of size at least `k` are linked by `k`
disjoint paths. -/
theorem IsKConnected.hasDisjointPaths (h : G.IsKConnected k) (hS : k ≤ #S) (hT : k ≤ #T) :
    G.HasDisjointPaths k S T := by
  apply (G.menger S T).of_le
  apply le_kappa
  intro A B hsep hSA hTB
  by_cases hp : IsProper A B
  · exact (G.isKConnected_iff h.1).1 h A B hsep hp
  · unfold IsProper at hp
    rw [not_and_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty,
      sdiff_eq_empty_iff_subset, sdiff_eq_empty_iff_subset] at hp
    rcases hp with hAB | hBA
    · exact le_trans hS (card_le_card (subset_inter hSA (hSA.trans hAB)))
    · exact le_trans hT (card_le_card (subset_inter (hTB.trans hBA) hTB))

/-! ## Part 6: Menger's theorem, Version 2 -/

variable (G) in
/-- The orders of the separations `(A, B)` with `x ∈ A \ B` and `y ∈ B \ A`. -/
def sepOrdersVert (x y : V) : Set ℕ :=
  {n | ∃ A B : Finset V, G.IsSeparation A B ∧ x ∈ A ∧ x ∉ B ∧ y ∈ B ∧ y ∉ A ∧ #(A ∩ B) = n}

variable (G) in
/-- `κ_G(x, y)` for non-adjacent vertices `x, y`: the minimum order of a separation `(A, B)` of
`G` with `x ∈ A \ B` and `y ∈ B \ A`. -/
noncomputable def kappaVert (x y : V) : ℕ := sInf (G.sepOrdersVert x y)

/-- For non-adjacent `x ≠ y`, `(V \ {y}, V \ {x})` is such a separation. -/
theorem sepOrdersVert_nonempty (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    (G.sepOrdersVert x y).Nonempty := by
  refine ⟨_, univ.erase y, univ.erase x, ⟨?_, ?_⟩, mem_erase.2 ⟨hne, mem_univ _⟩, ?_,
    mem_erase.2 ⟨hne.symm, mem_univ _⟩, ?_, rfl⟩
  · rw [eq_univ_iff_forall]
    intro v
    by_cases hv : v = y
    · rw [hv]
      exact mem_union_right _ (mem_erase.2 ⟨hne.symm, mem_univ _⟩)
    · exact mem_union_left _ (mem_erase.2 ⟨hv, mem_univ _⟩)
  · intro a ha b hb hab
    rw [mem_sdiff, mem_erase, mem_erase] at ha hb
    have hax : a = x := by
      by_contra h
      exact ha.2 ⟨h, mem_univ _⟩
    have hby : b = y := by
      by_contra h
      exact hb.2 ⟨h, mem_univ _⟩
    rw [hax, hby] at hab
    exact hxy hab
  · rw [mem_erase]
    exact fun h ↦ h.1 rfl
  · rw [mem_erase]
    exact fun h ↦ h.1 rfl

theorem kappaVert_le (h : G.IsSeparation A B) (hxA : x ∈ A) (hxB : x ∉ B) (hyB : y ∈ B)
    (hyA : y ∉ A) : G.kappaVert x y ≤ #(A ∩ B) :=
  Nat.sInf_le ⟨A, B, h, hxA, hxB, hyB, hyA, rfl⟩

theorem exists_isSeparation_card_eq_kappaVert (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    ∃ A B : Finset V, G.IsSeparation A B ∧ x ∈ A ∧ x ∉ B ∧ y ∈ B ∧ y ∉ A ∧
      #(A ∩ B) = G.kappaVert x y :=
  Nat.sInf_mem (sepOrdersVert_nonempty hne hxy)

theorem le_kappaVert (hne : x ≠ y) (hxy : ¬ G.Adj x y)
    (h : ∀ A B : Finset V, G.IsSeparation A B → x ∈ A → x ∉ B → y ∈ B → y ∉ A → k ≤ #(A ∩ B)) :
    k ≤ G.kappaVert x y := by
  obtain ⟨A, B, hsep, hxA, hxB, hyB, hyA, hk⟩ := exists_isSeparation_card_eq_kappaVert hne hxy
  rw [← hk]
  exact h A B hsep hxA hxB hyB hyA

/-- Two `(x, y)`-paths are *internally disjoint* if they share no vertex other than `x`, `y`. -/
def InternallyDisjoint {x y : V} (p q : G.Walk x y) : Prop :=
  ∀ v ∈ p.support, v ∈ q.support → v = x ∨ v = y

variable (G) in
/-- `G` has `k` pairwise internally disjoint `(x, y)`-paths. -/
def HasInternallyDisjointPaths (k : ℕ) (x y : V) : Prop :=
  ∃ P : Fin k → G.Path x y, ∀ i j, i ≠ j → InternallyDisjoint (P i).1 (P j).1

theorem HasInternallyDisjointPaths.of_le (hkn : k ≤ n) (h : G.HasInternallyDisjointPaths n x y) :
    G.HasInternallyDisjointPaths k x y := by
  obtain ⟨P, hP⟩ := h
  refine ⟨fun i ↦ P (Fin.castLE hkn i), fun i j hij ↦ hP _ _ ?_⟩
  intro h
  exact hij (Fin.castLE_injective hkn h)

/-- The easy half of Version 2: `k` internally disjoint `(x, y)`-paths meet the separator of a
separation `(A, B)` with `x ∈ A \ B`, `y ∈ B \ A` in `k` distinct vertices. -/
theorem le_card_inter_of_hasInternallyDisjointPaths (hsep : G.IsSeparation A B) (hxA : x ∈ A)
    (hxB : x ∉ B) (hyB : y ∈ B) (hyA : y ∉ A) (h : G.HasInternallyDisjointPaths k x y) :
    k ≤ #(A ∩ B) := by
  obtain ⟨P, hP⟩ := h
  choose w hw hwA hwB using fun i ↦ hsep.exists_mem_inter_of_walk (P i).1 hxA hyB
  have hinj : Function.Injective w := by
    intro i j hij
    by_contra hne
    rcases hP i j hne (w i) (hw i) (by rw [hij]; exact hw j) with h | h
    · have h' := hwB i
      rw [h] at h'
      exact hxB h'
    · have h' := hwA i
      rw [h] at h'
      exact hyA h'
  calc k = #(univ : Finset (Fin k)) := by simp
    _ ≤ #(A ∩ B) :=
      card_le_card_of_injOn w (fun i _ ↦ mem_coe.2 (mem_inter.2 ⟨hwA i, hwB i⟩)) hinj.injOn

theorem le_kappaVert_of_hasInternallyDisjointPaths (hne : x ≠ y) (hxy : ¬ G.Adj x y)
    (h : G.HasInternallyDisjointPaths k x y) : k ≤ G.kappaVert x y :=
  le_kappaVert hne hxy fun A B hsep hxA hxB hyB hyA ↦
    le_card_inter_of_hasInternallyDisjointPaths hsep hxA hxB hyB hyA h

/-- The reduction of Version 2 to Menger's theorem. Let `N(x)`, `N(y)` be the neighbourhoods of
`x` and `y`. Then `κ_G(x, y) = κ_{G - x - y}(N(x), N(y))`. (The notes work with
`X = N(x) ∪ {x}` and `Y = N(y) ∪ {y}` inside `G`; deleting `x` and `y` instead makes the final
extension of the paths by `x` and `y` immediate.) -/
theorem kappaVert_eq_kappa_restrict [DecidableRel G.Adj] (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    G.kappaVert x y =
      (G.restrict (univ \ {x, y})).kappa (G.neighborFinset x) (G.neighborFinset y) := by
  apply le_antisymm
  · -- a separation `(A, B)` of `G - x - y` with `N(x) ⊆ A`, `N(y) ⊆ B` gives the separation
    -- `(A ∪ {x} \ {y}, B ∪ {y} \ {x})` of `G`, whose separator is contained in `A ∩ B`
    obtain ⟨A, B, hsep, hNx, hNy, hcard⟩ :=
      (G.restrict (univ \ {x, y})).exists_isSeparation_card_eq_kappa (G.neighborFinset x)
        (G.neighborFinset y)
    rw [← hcard]
    have hsep1 : G.IsSeparation (insert x (A.erase y)) (insert y (B.erase x)) := by
      refine ⟨?_, ?_⟩
      · rw [eq_univ_iff_forall]
        intro v
        by_cases hvx : v = x
        · exact mem_union_left _ (mem_insert.2 (Or.inl hvx))
        by_cases hvy : v = y
        · exact mem_union_right _ (mem_insert.2 (Or.inl hvy))
        rcases hsep.mem_or_mem v with h | h
        · exact mem_union_left _ (mem_insert_of_mem (mem_erase.2 ⟨hvy, h⟩))
        · exact mem_union_right _ (mem_insert_of_mem (mem_erase.2 ⟨hvx, h⟩))
      · intro a ha b hb hab
        rw [mem_sdiff] at ha hb
        obtain ⟨ha1, ha2⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        have hbx : b ≠ x := by
          intro h
          rw [h] at hb1
          rcases mem_insert.1 hb1 with h' | h'
          · exact hne h'
          · exact (mem_erase.1 h').1 rfl
        have hay : a ≠ y := by
          intro h
          rw [h] at ha1
          rcases mem_insert.1 ha1 with h' | h'
          · exact hne h'.symm
          · exact (mem_erase.1 h').1 rfl
        by_cases hax : a = x
        · -- `b ∈ N(x) ⊆ A` and `b ≠ x`, so `b ∉ A ∪ {x} \ {y}` forces `b = y`
          rw [hax] at hab
          have hbA : b ∈ A := hNx ((mem_neighborFinset _ _ _).2 hab)
          by_cases hby : b = y
          · rw [hby] at hab
            exact hxy hab
          · exact hb2 (mem_insert_of_mem (mem_erase.2 ⟨hby, hbA⟩))
        by_cases hby : b = y
        · rw [hby] at hab
          have haB : a ∈ B := hNy ((mem_neighborFinset _ _ _).2 hab.symm)
          exact ha2 (mem_insert_of_mem (mem_erase.2 ⟨hax, haB⟩))
        -- otherwise `ab` is an edge of `G - x - y` from `A \ B` to `B \ A`
        have haA : a ∈ A := (mem_erase.1 ((mem_insert.1 ha1).resolve_left hax)).2
        have hbB : b ∈ B := (mem_erase.1 ((mem_insert.1 hb1).resolve_left hby)).2
        have haB : a ∉ B := fun h ↦ ha2 (mem_insert_of_mem (mem_erase.2 ⟨hax, h⟩))
        have hbA : b ∉ A := fun h ↦ hb2 (mem_insert_of_mem (mem_erase.2 ⟨hby, h⟩))
        apply hsep.not_adj a (mem_sdiff.2 ⟨haA, haB⟩) b (mem_sdiff.2 ⟨hbB, hbA⟩)
        refine ⟨hab, ?_, ?_⟩
        · rw [mem_sdiff, mem_insert, mem_singleton]
          exact ⟨mem_univ _, fun h ↦ h.elim hax hay⟩
        · rw [mem_sdiff, mem_insert, mem_singleton]
          exact ⟨mem_univ _, fun h ↦ h.elim hbx hby⟩
    have hxB : x ∉ insert y (B.erase x) := by
      intro h
      rcases mem_insert.1 h with h | h
      · exact hne h
      · exact (mem_erase.1 h).1 rfl
    have hyA : y ∉ insert x (A.erase y) := by
      intro h
      rcases mem_insert.1 h with h | h
      · exact hne h.symm
      · exact (mem_erase.1 h).1 rfl
    calc G.kappaVert x y ≤ #(insert x (A.erase y) ∩ insert y (B.erase x)) :=
          kappaVert_le hsep1 (mem_insert_self _ _) hxB (mem_insert_self _ _) hyA
      _ ≤ #(A ∩ B) := by
          apply card_le_card
          intro v hv
          rw [mem_inter, mem_insert, mem_insert, mem_erase, mem_erase] at hv
          rw [mem_inter]
          rcases hv with ⟨hv1 | ⟨hvy, hvA⟩, hv2 | ⟨hvx, hvB⟩⟩
          · exact absurd (hv1.symm.trans hv2) hne
          · exact absurd hv1 hvx
          · exact absurd hv2 hvy
          · exact ⟨hvA, hvB⟩
  · -- a separation `(A, B)` of `G` with `x ∈ A \ B`, `y ∈ B \ A` is a separation of `G - x - y`
    -- with `N(x) ⊆ A` and `N(y) ⊆ B`
    obtain ⟨A, B, hsep, hxA, hxB, hyB, hyA, hcard⟩ := exists_isSeparation_card_eq_kappaVert hne hxy
    rw [← hcard]
    apply kappa_le (hsep.anti (G.restrict_le _))
    · intro b hb
      rw [mem_neighborFinset] at hb
      exact hsep.mem_of_adj hxA hxB hb
    · intro a ha
      rw [mem_neighborFinset] at ha
      exact hsep.symm.mem_of_adj hyB hyA ha

variable (G) in
/-- **Menger's Theorem (Version 2).** For non-adjacent distinct vertices `x, y` of `G` there are
`κ_G(x, y)` internally disjoint `(x, y)`-paths in `G`. -/
theorem menger_vertex (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    G.HasInternallyDisjointPaths (G.kappaVert x y) x y := by
  classical
  rw [kappaVert_eq_kappa_restrict hne hxy]
  set m := (G.restrict (univ \ {x, y})).kappa (G.neighborFinset x) (G.neighborFinset y) with hm
  -- `m` disjoint `(N(x), N(y))`-paths in `G - x - y`, by Menger's theorem
  obtain ⟨P, hP⟩ := (G.restrict (univ \ {x, y})).menger (G.neighborFinset x) (G.neighborFinset y)
  have hadj1 : ∀ i, G.Adj x (P i).first := fun i ↦ (mem_neighborFinset _ _ _).1 (P i).first_mem
  have hadj2 : ∀ i, G.Adj (P i).last y :=
    fun i ↦ ((mem_neighborFinset _ _ _).1 (P i).last_mem).symm
  -- these paths avoid `x` and `y`
  have hsupp : ∀ i, ∀ v ∈ (P i).walk.support, v ∈ univ \ ({x, y} : Finset V) := by
    intro i v hv
    refine mem_of_mem_support_restrict ?_ hv
    have h := hadj1 i
    rw [mem_sdiff, mem_insert, mem_singleton]
    refine ⟨mem_univ _, ?_⟩
    rintro (h' | h')
    · rw [h'] at h
      exact G.irrefl h
    · rw [h'] at h
      exact hxy h
  have hx : ∀ i, x ∉ (P i).walk.support := by
    intro i h
    have h' := hsupp i x h
    rw [mem_sdiff, mem_insert] at h'
    exact h'.2 (Or.inl rfl)
  have hy : ∀ i, y ∉ (P i).walk.support := by
    intro i h
    have h' := hsupp i y h
    rw [mem_sdiff, mem_insert, mem_singleton] at h'
    exact h'.2 (Or.inr rfl)
  -- extend each path by `x` at the front and `y` at the end
  let W : ∀ i, G.Walk (P i).first (P i).last := fun i ↦ (P i).walk.mapLe (G.restrict_le _)
  have hW : ∀ i, (W i).support = (P i).walk.support :=
    fun i ↦ Walk.support_mapLe_eq_support _ _
  have hWp : ∀ i, (W i).IsPath := fun i ↦ (P i).isPath.mapLe _
  let R : Fin m → G.Path x y := fun i ↦ ⟨Walk.cons (hadj1 i) ((W i).concat (hadj2 i)), by
    rw [Walk.cons_isPath_iff]
    refine ⟨(hWp i).concat ?_ (hadj2 i), ?_⟩
    · rw [hW]
      exact hy i
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton, hW]
      rintro (h | h)
      · exact hx i h
      · exact hne h⟩
  have hmem : ∀ i, ∀ v, v ∈ (R i).1.support ↔ v = x ∨ v ∈ (P i).walk.support ∨ v = y := by
    intro i v
    show v ∈ (Walk.cons (hadj1 i) ((W i).concat (hadj2 i))).support ↔ _
    rw [Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append,
      List.mem_singleton, hW]
  refine ⟨R, fun i j hij v hvi hvj ↦ ?_⟩
  rw [hmem] at hvi hvj
  rcases hvi with h | h | h
  · exact Or.inl h
  · rcases hvj with h' | h' | h'
    · exact Or.inl h'
    · exact absurd (STPath.mem_verts.2 h')
        (Finset.disjoint_left.1 (hP i j hij) (STPath.mem_verts.2 h))
    · exact Or.inr h'
  · exact Or.inr h

variable (G) in
/-- Version 2, spelled out: the maximum number of internally disjoint `(x, y)`-paths is
exactly `κ_G(x, y)`. -/
theorem hasInternallyDisjointPaths_iff (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    G.HasInternallyDisjointPaths k x y ↔ k ≤ G.kappaVert x y :=
  ⟨le_kappaVert_of_hasInternallyDisjointPaths hne hxy, fun h ↦ (G.menger_vertex hne hxy).of_le h⟩

/-! ## Part 7: the global version -/

variable (G) in
/-- **Global Version of Menger's Theorem.** For `k ∈ ℕ` and a graph `G` on at least `k + 1`
vertices, the following are equivalent:
1. `G` is `k`-connected;
2. `G` has no proper `(k - 1)`-separation, i.e. every proper separation has order `≥ k`;
3. any two non-adjacent vertices `x ≠ y` are joined by `k` internally disjoint paths. -/
theorem menger_global (hV : k < Fintype.card V) :
    [G.IsKConnected k,
      ∀ A B : Finset V, G.IsSeparation A B → IsProper A B → k ≤ #(A ∩ B),
      ∀ x y : V, x ≠ y → ¬ G.Adj x y → G.HasInternallyDisjointPaths k x y].TFAE := by
  tfae_have 1 ↔ 2 := G.isKConnected_iff hV
  tfae_have 2 → 3 := by
    intro h x y hne hxy
    apply (G.menger_vertex hne hxy).of_le
    apply le_kappaVert hne hxy
    intro A B hsep hxA hxB hyB hyA
    exact h A B hsep ⟨⟨x, mem_sdiff.2 ⟨hxA, hxB⟩⟩, ⟨y, mem_sdiff.2 ⟨hyB, hyA⟩⟩⟩
  tfae_have 3 → 2 := by
    intro h A B hsep hprop
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hprop
    rw [mem_sdiff] at hx hy
    have hne : x ≠ y := by
      intro hxy
      rw [hxy] at hx
      exact hx.2 hy.1
    have hxy : ¬ G.Adj x y := hsep.not_adj x (mem_sdiff.2 hx) y (mem_sdiff.2 hy)
    exact le_card_inter_of_hasInternallyDisjointPaths hsep hx.1 hx.2 hy.1 hy.2 (h x y hne hxy)
  tfae_finish

/-- In a `k`-connected graph, any two non-adjacent vertices are joined by `k` internally disjoint
paths. -/
theorem IsKConnected.hasInternallyDisjointPaths (h : G.IsKConnected k) (hne : x ≠ y)
    (hxy : ¬ G.Adj x y) : G.HasInternallyDisjointPaths k x y := by
  have h2 := (G.isKConnected_iff h.1).1 h
  apply (G.menger_vertex hne hxy).of_le
  apply le_kappaVert hne hxy
  intro A B hsep hxA hxB hyB hyA
  exact h2 A B hsep ⟨⟨x, mem_sdiff.2 ⟨hxA, hxB⟩⟩, ⟨y, mem_sdiff.2 ⟨hyB, hyA⟩⟩⟩

/-! ## Part 8: edge-connectivity -/

variable (G) in
/-- `F` is an *edge-cut* of `G` if `G - F` has more connected components than `G`. -/
def IsEdgeCut (F : Set (Sym2 V)) : Prop :=
  Nat.card G.ConnectedComponent < Nat.card (G.deleteEdges F).ConnectedComponent

/-- If `s` and `t` are connected in `G` but not in `G - F`, then `F` is an edge-cut. -/
theorem isEdgeCut_of_not_reachable {F : Set (Sym2 V)} {s t : V} (h : G.Reachable s t)
    (hF : ¬ (G.deleteEdges F).Reachable s t) : G.IsEdgeCut F := by
  classical
  unfold IsEdgeCut
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective _
    (ConnectedComponent.surjective_map_ofLE (deleteEdges_le F))
  intro hinj
  apply hF
  rw [← ConnectedComponent.eq]
  apply hinj
  rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk]
  exact ConnectedComponent.eq.2 h

variable (G) in
/-- The sizes of the edge sets `F` such that `s` and `t` lie in different components of `G - F`. -/
def edgeCutSizes (s t : V) : Set ℕ :=
  {n | ∃ F : Finset (Sym2 V), ¬ (G.deleteEdges ↑F).Reachable s t ∧ #F = n}

variable (G) in
/-- `λ_G(s, t)`: the smallest size of a set `F` of edges such that `s` and `t` lie in different
components of `G - F`. -/
noncomputable def lambda (s t : V) : ℕ := sInf (G.edgeCutSizes s t)

theorem edgeCutSizes_nonempty {s t : V} (hst : s ≠ t) : (G.edgeCutSizes s t).Nonempty := by
  refine ⟨_, univ, ?_, rfl⟩
  rintro ⟨p⟩
  obtain ⟨w, h, -, -⟩ := p.exists_eq_cons_of_ne hst
  rw [deleteEdges_adj] at h
  apply h.2
  rw [coe_univ]
  exact Set.mem_univ _

/-- Two walks are *edge-disjoint* if they have no edge in common. -/
def EdgeDisjoint {u v : V} (p q : G.Walk u v) : Prop :=
  ∀ e ∈ p.edges, e ∉ q.edges

variable (G) in
/-- `G` has `k` pairwise edge-disjoint `(s, t)`-paths. -/
def HasEdgeDisjointPaths (k : ℕ) (s t : V) : Prop :=
  ∃ P : Fin k → G.Path s t, ∀ i j, i ≠ j → EdgeDisjoint (P i).1 (P j).1

/-- The easy direction: every `(s, t)`-path uses an edge of a set `F` separating `s` from `t`, and
edge-disjoint paths use distinct edges. -/
theorem le_lambda_of_hasEdgeDisjointPaths {s t : V} (hst : s ≠ t)
    (h : G.HasEdgeDisjointPaths k s t) : k ≤ G.lambda s t := by
  obtain ⟨F, hF, hcard⟩ := Nat.sInf_mem (edgeCutSizes_nonempty (G := G) hst)
  unfold lambda
  rw [← hcard]
  obtain ⟨P, hP⟩ := h
  have hex : ∀ i, ∃ e ∈ (P i).1.edges, e ∈ F := by
    intro i
    by_contra hcon
    push Not at hcon
    exact hF ⟨(P i).1.toDeleteEdges ↑F (fun e he hef ↦ hcon e he (mem_coe.1 hef))⟩
  choose f hf hfF using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hP i j hne (f i) (hf i) (by rw [hij]; exact hf j)
  calc k = #(univ : Finset (Fin k)) := by simp
    _ ≤ #F := card_le_card_of_injOn f (fun i _ ↦ mem_coe.2 (hfF i)) hinj.injOn

variable (G) in
/-- **Menger's Theorem for Edge-Connectivity.** For distinct vertices `s, t` there are
`λ_G(s, t)` edge-disjoint `(s, t)`-paths in `G`.

The notes leave the proof as an exercise (Exercise Sheet 2). The standard argument applies
Menger's theorem to an auxiliary graph: the line graph of `G` with two new vertices `s'`, `t'`
joined to the edges at `s` and at `t`; disjoint `(s', t')`-paths there correspond to edge-disjoint
`(s, t)`-paths in `G`, and separations there correspond to edge-cuts. Building this auxiliary
graph and the two correspondences is a sizeable formalisation project, which we do not carry
out here. -/
theorem menger_edge {s t : V} (hst : s ≠ t) : G.HasEdgeDisjointPaths (G.lambda s t) s t := by
  sorry

/-! ## Part 9: examples for you to try

Delete the `sorry`s. Everything can be done with the lemmas of this file. Solutions are at the
end of the file.
-/

section exercises

/-- 1. `(V(G), B)` is a `#B`-separation for every `B`. -/
example (B : Finset V) : G.IsKSeparation #B univ B := by
  sorry

/-- 2. If `S ⊆ T`, then `κ_G(S, T) = #S`. -/
example (hST : S ⊆ T) : G.kappa S T = #S := by
  sorry

/-- 3. A `(k + 1)`-connected graph is `k`-connected. -/
example (h : G.IsKConnected (k + 1)) : G.IsKConnected k := by
  sorry

/-- 4. `κ_G(S, T)` is monotone in `S` and `T`. -/
example {S' T' : Finset V} (hS : S ⊆ S') (hT : T ⊆ T') : G.kappa S T ≤ G.kappa S' T' := by
  sorry

/-- 5. There are at most `#S` disjoint `(S, T)`-paths. -/
example (h : G.HasDisjointPaths k S T) : k ≤ #S := by
  sorry

/-! ### Solutions -/

/-- 1. -/
example (B : Finset V) : G.IsKSeparation #B univ B := by
  refine ⟨G.isSeparation_univ_left B, ?_⟩
  rw [univ_inter]

/-- 2. -/
example (hST : S ⊆ T) : G.kappa S T = #S := by
  apply le_antisymm (G.kappa_le_card_left S T)
  have h := G.card_inter_le_kappa S T
  rwa [inter_eq_left.2 hST] at h

/-- 3. -/
example (h : G.IsKConnected (k + 1)) : G.IsKConnected k := by
  obtain ⟨hV, hX⟩ := h
  refine ⟨by omega, fun X hXk ↦ hX X (by omega)⟩

/-- 4. -/
example {S' T' : Finset V} (hS : S ⊆ S') (hT : T ⊆ T') : G.kappa S T ≤ G.kappa S' T' := by
  obtain ⟨A, B, hsep, hSA, hTB, h⟩ := G.exists_isSeparation_card_eq_kappa S' T'
  rw [← h]
  exact kappa_le hsep (hS.trans hSA) (hT.trans hTB)

/-- 5. -/
example (h : G.HasDisjointPaths k S T) : k ≤ #S :=
  le_trans (le_kappa_of_hasDisjointPaths h) (G.kappa_le_card_left S T)

end exercises

end SimpleGraph
