## Cheats vs Comparator

## 1. The demo

`Challenge.lean`: the statements we want proved, with `sorry` as proof. We assume the statements are "faithful".
`Solution.lean`: the same statements with proofs.
`comparator.json`: which theorems to check (`comm_example`, `small`) and which axioms are allowed (`propext`, `Quot.sound`, `Classical.choice`)

The challenge:

```lean
theorem comm_example (a b : Nat) : a + b = b + a := by sorry
theorem small : 2 + 3 = 5 := by sorry
```

The honest solution (what `Solution.lean` contains now):

```lean
theorem comm_example (a b : Nat) : a + b = b + a := by omega
theorem small : 2 + 3 = 5 := by decide
```

Run it from the course folder `lean-course` 

```
lake comparator --config FormalisingMathematics2026/1_Comparator/comparator.json
```

Output: `Your solution is okay!`, exit code 0. A rejection prints `error: ...` and exits with code 1. 

What Comparator does, in five steps:

1. Builds `Challenge` and `Solution` inside a sandbox (the code of Solution.lean cannot touch the rest of the computer).
2. Exports both: every definition and proof is written out as plain data. Lean's compiled `.olean` files are not loaded into the judge itself.
3. Compares each named theorem's statement, and every definition the statement uses, constant by constant.
4. Collects all axioms each named theorem depends on and compares them with the allowed list.
5. Replays the solution's proofs through Lean's kernel.

The honest proof uses `propext` and `Quot.sound` (through `omega`); both are on the allowed list. `#print axioms` shows the same:

```
'comm_example' depends on axioms: [propext, Quot.sound]
'small' does not depend on any axioms
```

## 2. Six cheats

To try one, replace the contents of `Solution.lean` with the cheat and run the same command. 

### Cheat 1: `sorry`

```lean
theorem comm_example (a b : Nat) : a + b = b + a := by sorry
theorem small : 2 + 3 = 5 := by decide
```

- Compiles? Yes, with only a warning ("declaration uses `sorry`").
- `#print axioms comm_example`: `[sorryAx]`. Behind the scenes `sorry` is an axiom that proves anything.
- Comparator: `Illegal axiom detected: 'sorryAx'`.

### Cheat 2: your own axiom

```lean
axiom new_axiom : ∀ a b : Nat, a + b = b + a
theorem comm_example (a b : Nat) : a + b = b + a := new_axiom a b
theorem small : 2 + 3 = 5 := by decide
```

- Compiles? Yes, with no warning at all. `axiom` simply declares something true.
- `#print axioms comm_example`: `[cheat]`.
- Comparator: `Illegal axiom detected: 'new_axiom'`.

### Cheat 3: prove an easier statement

```lean
theorem comm_example (a b : Nat) : a + b = a + b := rfl
theorem small : 2 + 3 = 5 := by decide
```

- Compiles? Yes. The name is right, the statement is not: `a + b = a + b` instead of `a + b = b + a`.
- `#print axioms comm_example`: `does not depend on any axioms`. Looks perfect.
- Comparator: `Challenge and solution theorem statement do not match: 'comm_example'` 

### Cheat 4: change what `+` means

```lean
theorem small : 2 + 3 = 5 := by decide
local instance : Add Nat := ⟨fun _ _ => 0⟩
theorem comm_example (a b : Nat) : a + b = b + a := rfl
```

- Compiles? Yes. After the `local instance` line, `a + b` means `0` (`+` is found through the `Add` class). Then both sides are `0`, and `rfl` proves it.
- The statement *text* is identical to the challenge. Only its meaning changed.
- `#print axioms comm_example`: `does not depend on any axioms`.
- Comparator: `Challenge and solution theorem statement do not match: 'comm_example'`. It compares what the statement means, constant by constant, not the text, so the different `+` shows up.

`small` comes first on purpose: below the instance line, `2 + 3` would also be `0` and `decide` would fail, so the file would not even build.

### Cheat 5: `native_decide` in a checked theorem

```lean
theorem comm_example (a b : Nat) : a + b = b + a := by omega
theorem small : 2 + 3 = 5 := by native_decide
```

- Compiles? Yes. `native_decide` runs a compiled program to evaluate `2 + 3 = 5` instead of letting the kernel check it.
- The price: Lean adds an axiom that says "the compiled program's answer is correct". `#print axioms small`: `[small._native.native_decide.ax_1_1]`.
- Comparator: `Illegal axiom detected: 'small._native.native_decide.ax_1_1'`.

This is not cheating in the dishonest sense: the statement is true. But the proof now trusts the whole compiler, not just the kernel, and the challenge did not allow that. A challenge that does allow it would put the axiom on the permitted list by adding "small._native.native_decide.ax_1_1".

### Cheat 6: Cheating in an extra theorem.

```lean
theorem comm_example (a b : Nat) : a + b = b + a := by omega
theorem small : 2 + 3 = 5 := by decide
theorem extra : 10 * 10 = 100 := by native_decide
```

- Compiles? Yes.
- `#print axioms extra`: `[extra._native.native_decide.ax_1_1]`.
- Comparator: `Your solution is okay!` **Accepted.**

Comparator only judges the theorems named in `comparator.json`. `extra` is not one of them, and neither named theorem uses it, so its axiom never enters their axiom list. If `comm_example` used `extra` in its proof, the axiom would be collected and the solution rejected.

So this is not a hole in the guarantee, it is the limit of what is guaranteed: the named theorems are proved, and nothing is said about anything else in the file. If you also want "no `sorry` or strange axiom anywhere in the file", you need a second check, such as `lake check`, or a search of the file for `sorry` and `axiom`.

## 3. Summary

Three kinds of check are at work:

- **Axioms** (cheats 1, 2, 5): what does the proof ultimately rely on?
- **Statements** (cheats 3, 4): is it the theorem that was asked for?
- **Scope** (cheat 6): which theorems are protected by Comparator at all?

What Comparator still trusts: the challenge file is faithful, Lean's kernel is bug-free, and the sandbox. 

We trust in the sandbox in the following sense: The sandbox—e.g., Bubblewrap, together with Linux’s namespace isolation—successfully prevents untrusted build-time code from affecting the host or the verdict.

