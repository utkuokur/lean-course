/-
`import Mathlib` imports everything.
(all the category theory, analysis, algebra, etc)

It is convenient when it works, but some computers can struggle a bit.

If you want to save the computer resources, in the lectures so far,
we used the following:
-/

import Mathlib.Data.Nat.Notation    -- ℕ
import Mathlib.Data.Int.Notation    -- ℤ
import Mathlib.Data.Rat.Init        -- ℚ
import Mathlib.Data.Real.Basic      -- ℝ
import Mathlib.Data.Fin.VecNotation -- ![2,3,4]
import Mathlib.Util.Delaborators    -- Π n : ℕ, Fin n

-- not used yet:
import Mathlib.Tactic               -- advanced tactics

/-
next to importing less files, it is also possible to
skip importing the proofs. Type `module` before listing
all the imports, so for example
```
module
import Mathlib.Data.Nat.Notation    -- ℕ
import Mathlib.Data.Int.Notation    -- ℤ
import Mathlib.Data.Rat.Init        -- ℚ
```
-/
