# Comparator: does the proof prove the right theorem?

You give Comparator two Lean files: `Challenge.lean` with the statements (proved by `sorry`) and `Solution.lean` with the same statements and real proofs. It answers `Your solution is okay!` only if the solution proves exactly these statements and uses no `sorry`, no extra axiom and no `native_decide`. It is part of Lean (the command `lake comparator`), so nothing to download except one small program.

The official upstream repository is [leanprover/comparator](https://github.com/leanprover/comparator). Comparator was merged into Lean core in v4.35.0 as `lake comparator`; the standalone repository is now archived.

## 1. Setup

Install bubblewrap (a Linux sandbox tool).

```
sudo apt install bubblewrap
```

## 2. Try the demo

Open a terminal in the course folder and run:
```
cd ~/Desktop/the_workspace/9_lean_course/lean-course
lake comparator --config FormalisingMathematics2026/Lecture12comparator/comparator.json
```
Here, `--config` tells Comparator which JSON configuration file to read. The path is relative to our current working directory, 
so for the example expects the command line must be run from the course package root. Since our comparator.json 
is not in the top folder, the command line 

```
lake comparator --config FormalisingMathematics2026/Lecture12comparator/comparator.json
```
would fail for us. 

We open a terminal and change directory to the **top-level course package folder**—the folder containing `lakefile.toml` and `lake-manifest.json`. We must remain in this folder when running Comparator:

```bash
lake comparator --config FormalisingMathematics2026/Lecture12comparator/comparator.json
```
The path passed to `--config` is interpreted relative to the **current working directory**, so the command above expects to be run from the course package root.

Do not run this command from inside `Lecture12comparator`: Comparator needs to resolve the project’s dependencies using the configuration and `lake-manifest.json` in the top-level course folder.

Also, running `lake comparator` without `--config` from the course root would look for `comparator.json` directly in the root folder. That file does not exist there; ours is inside `Lecture12comparator`, which is why the `--config` option is necessary.

After a few seconds the last line is `Your solution is okay!`. 

Next, put one of the cheats from [cheats.md](cheats.md) into 
`Solution.lean`, run the same command again, and read the error.

## 3. Check your own theorem

1. Make a new folder inside `FormalisingMathematics2026`, for example `MyCheck`.
2. Put two files into it. Both may import Mathlib.

   `Challenge.lean`:
   ```lean
   import Mathlib.Data.Real.Sqrt
   theorem sq_two : Real.sqrt 4 = 2 := by sorry
   ```

   `Solution.lean`:
   ```lean
   import Mathlib.Data.Real.Sqrt
   theorem sq_two : Real.sqrt 4 = 2 := by
     rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
     exact Real.sqrt_sq (by norm_num)
   ```

3. Put a third file, `comparator.json`, into the same folder with the following content.

   ```json
   {"challenge_module": "FormalisingMathematics2026.MyCheck.Challenge",
    "solution_module": "FormalisingMathematics2026.MyCheck.Solution",
    "theorem_names": ["sq_two"],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
   ```

   - The two module names are the file paths with dots instead of `/` and without `.lean`. 
   - `theorem_names`: the theorems to check, separated by commas.
   - `permitted_axioms`: These three are the standard axioms that all of Mathlib uses. For constructive mathematics, take out "Classical.choice".

4. From the course folder, run:

   ```
   lake comparator --config FormalisingMathematics2026/MyCheck/comparator.json
   ```

## 4. Reading the last line of the output

`Your solution is okay!`: accepted
`error: Illegal axiom detected: ...`: the proof uses `sorry`, its own `axiom`, or `native_decide`.
`error: Challenge and solution theorem statement do not match: ...`: the solution proves a different statement (even if it looks the same, e.g. after redefining `+`)
`error: ...` anything else. Read the lines above: often the solution does not compile.

Warnings while it builds are normal: `declaration uses 'sorry'` (the challenge is supposed to have `sorry`) and `consider adding 'module'`.

## 5. What it checks, and what not

It builds both files in the locked box (so a solution cannot touch local file system), then checks three things for each name in `theorem_names`:

1. **Same statement:** the statement means the same as in the challenge, symbol by symbol.
2. **Allowed axioms:** the proof, including all lemmas it uses, relies only on `permitted_axioms`.
3. **Kernel:** Lean's kernel accepts the proof.

It does not check theorems missing from `theorem_names`.
It trusts the challenge: if the statement in `Challenge.lean` is not faithful, then a proof of it is still accepted. 