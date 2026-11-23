import Mathlib

set_option linter.all false

/-
NOTES
-/

/-
## Cross-reference tags: `@[wikidata ...]`, `@[stacks ...]`, ...

**Summary.** Some Mathlib declarations carry a tag that links them to an entry
in an external database, for example the definition of `IsOpen`:
```
@[wikidata Q213363]
def IsOpen : Set X → Prop := TopologicalSpace.IsOpen
```
Wikidata (https://www.wikidata.org) is a free online database run by the
Wikimedia Foundation, the organisation behind Wikipedia. It gives every concept
a fixed ID: `Q213363` is "open set" (https://www.wikidata.org/wiki/Q213363).
Such a tag links the Lean declaration to that entry, so that tools and websites
can connect Mathlib to other sources. It is only a label: it changes nothing in
the definition or in proofs.

Each database has its own tag and a command that lists all Mathlib declarations
carrying it:
* `@[wikidata ...]`: Wikidata, https://www.wikidata.org
  (`#wikidata_tags`, about 160 declarations)
* `@[stacks ...]`: Stacks Project (algebraic geometry),
  https://stacks.math.columbia.edu (`#stacks_tags`, about 575 declarations)
* `@[kerodon ...]`: Kerodon (higher category theory), https://kerodon.net
  (`#kerodon_tags`, 16 declarations)
* `@[dlmf ...]`: Digital Library of Mathematical Functions,
  https://dlmf.nist.gov (`#dlmf_tags`, 14 declarations)
* `@[lmfdb ...]` (LMFDB, https://www.lmfdb.org) and `@[pibase ...]`
  (π-Base, https://pi-base.org) exist too, but no declaration uses them yet.

**Official source.** Mathlib's file `Mathlib/Tactic/CrossRefAttribute.lean`:
"This file provides attributes for tagging Mathlib results with cross-references
to entries in external mathematical databases".
-/

-- uncomment to see a long list
-- #stacks_tags
-- #wikidata_tags

/-
## `irreducible_def`

**Summary.** `irreducible_def` works like `def`, but Lean does not unfold the new
definition by itself; for example, `rfl` cannot see inside it. To use the
definition, rewrite with the lemma that the command creates automatically,
named with `_def` at the end. Mathlib uses this for definitions that should only
be used through their lemmas, e.g. the neighbourhood filter `nhds` with its
lemma `nhds_def`.

**Official source.** Mathlib's file `Mathlib/Tactic/IrreducibleDef.lean`:
"This file defines an `irreducible_def` command, which works almost like the
`def` command except that the introduced definition does not reduce to the value.
Instead, the command adds a `_def` lemma which can be used for rewriting."
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/IrreducibleDef.html#Lean.Elab.Command.command_Irreducible_def____
-/

irreducible_def double (n : ℕ) : ℕ := n + n

#check double_def   -- double_def (n : ℕ) : double n = n + n

example : double 2 = 4 := by
  -- rfl            -- fails: `rfl` cannot see inside `double`
  rw [double_def]   -- the goal becomes `2 + 2 = 4`, which `rw` closes by itself

#check nhds_def     -- the `_def` lemma of `nhds`

/-
## Usage of `rw`

-- `rw` works here:
example : s ⊆ f ⁻¹' (f '' s) := by
  intro x hx
  rw [Set.preimage]
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  use x

-- `rw` fails here:
theorem unproven_fact : s ⊆ t ↔ ∀a, a ∈ s → a ∈ t := by
  rw [Set.Subset]
  sorry

Last week, we explained this by saying that `rw` requires syntactical equality. This is correct, but not the full story. It turns out that syntactical equality does not require that the argument of `rw` is found letter-by-letter in the goal state. Rather, it means that the "internal expressions" Lean builds for them are the same. In the first example, the goal state before `rw` is

x ∈ f ⁻¹' f '' s

which is syntactically equal to

x ∈ Set.preimage f (f '' s)

In the second example, the goal state before `rw` is

s ⊆ t ↔ ∀ a ∈ s, a ∈ t

This is definitionally equal to

s.Subset t ↔ ∀ a ∈ s, a ∈ t

However, it is syntactically equal only to
s ≤ t ↔ ∀ a ∈ s, a ∈ t
OR
LE.le s t ↔ ∀ a ∈ s, a ∈ t

Because, in Mathlib, `⊆` on sets is notation for `≤`, i.e., for LE.le (This makes a poset, if you know what a poset is.) The internal expression contains `LE.le`, not `Set.Subset`, so `rw [Set.Subset]` finds nothing to rewrite.

To see the internal expressions, we have to write `set_option pp.notation false in` before an example/lemma/theorem.

-/
