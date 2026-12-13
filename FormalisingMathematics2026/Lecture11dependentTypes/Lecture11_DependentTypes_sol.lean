import Mathlib

/-!
# Arithmetic expressions
-/
/-
Exercise:
  Extend the `Expr` with a variable `X`, and implement
  * evaluation at an integer point,
  * formal derivative
  * `String` representation
  * some degree of simplification
-/
set_option linter.hashCommand false

inductive Expr
  | value (x : ℤ)
  | X
  | plus (a b : Expr)
  | times (a b : Expr)
  deriving Repr, DecidableEq

namespace Expr

/-- Evaluate an expression, using `x` as the value of the variable `X`. -/
def evaluate (e : Expr) (x : ℤ) : ℤ :=
  match e with
  | .value n => n
  | .X => x
  | .plus a b => a.evaluate x + b.evaluate x
  | .times a b => a.evaluate x * b.evaluate x

/-- Differentiate an expression formally with respect to `X`. -/
def derivative : Expr → Expr
  | .value _ => .value 0
  | .X => .value 1
  | .plus a b => .plus a.derivative b.derivative
  | .times a b => .plus (.times a.derivative b) (.times a b.derivative)

/-- A fully parenthesized, unambiguous string representation. -/
def toString : Expr → String
  | .value n => ToString.toString n
  | .X => "X"
  | .plus a b => "(" ++ a.toString ++ " + " ++ b.toString ++ ")"
  | .times a b => "(" ++ a.toString ++ " * " ++ b.toString ++ ")"

instance : ToString Expr := ⟨Expr.toString⟩

/--
Simplify an expression from the bottom up.

Besides evaluating operations on two constants, this removes zeros in sums,
zeros in products, and ones in products. We do not implement
more elaborate rules such as collecting like terms.
-/
def simplify : Expr → Expr
  | .value n => .value n
  | .X => .X
  | .plus a b =>
      match a.simplify, b.simplify with
      | .value m, .value n => .value (m + n)
      | .value 0, b => b
      | a, .value 0 => a
      | a, b => .plus a b
  | .times a b =>
      match a.simplify, b.simplify with
      | .value m, .value n => .value (m * n)
      | .value 0, _ => .value 0
      | _, .value 0 => .value 0
      | .value 1, b => b
      | a, .value 1 => a
      | a, b => .times a b

end Expr

/-- The polynomial `3 * X * X + X + 1`. -/
def polynomial : Expr :=
  .plus (.times (.value 3) (.times .X .X)) (.plus .X (.value 1))

-- #eval toString polynomial
-- #eval polynomial.evaluate 2
-- #eval toString polynomial.derivative
-- #eval toString polynomial.derivative.simplify

-- Compile-time checks for evaluation, differentiation, and simplification.
#guard polynomial.evaluate 2 = 15
#guard polynomial.derivative.evaluate 2 = 13
#guard polynomial.derivative.simplify.evaluate 2 = 13
#guard toString polynomial.derivative.simplify = "((3 * (X + X)) + 1)"

/-!
Exercise:
# Vectors containing only zeros
-/

inductive VecInt : Nat → Type
| empty : VecInt 0
| cons {l : ℕ} (a : ℤ) (v : VecInt l) : VecInt (l + 1)

def VecInt2 (n : ℕ) := {l : List Nat // l.length = n}

structure VecInt3 (n : ℕ) where
  val : List Nat
  property : val.length = n

/-- The indexed-inductive vector containing `n` zeros. -/
def zeros : (n : ℕ) → VecInt n
  | 0 => .empty
  | n + 1 => .cons 0 (zeros n)

/-- The list-subtype vector containing `n` zeros. -/
def zeros2 (n : ℕ) : VecInt2 n :=
  ⟨List.replicate n 0, List.length_replicate⟩

/-- The structure-based vector containing `n` zeros. -/
def zeros3 (n : ℕ) : VecInt3 n where
  val := List.replicate n 0
  property := List.length_replicate

-- Compile-time checks for all three implementations.
example : zeros 3 = .cons 0 (.cons 0 (.cons 0 .empty)) := rfl
example : (zeros2 3).val = [0, 0, 0] := rfl
example : (zeros3 3).val = [0, 0, 0] := rfl

/-!
Prove statements below.
-/

example (A B : Prop) : A → B → A :=
  fun a _ ↦ a

example (A : Prop) (p : ℕ → Prop) :
    A → (∀ n : ℕ, A → p n) → (∀ n : ℕ, p n) :=
  fun a h n ↦ h n a

example (A B C : Prop) : (A → B → C) → (A → B) → (A → C) :=
  fun abc ab a ↦ abc a (ab a)


/-!
# Curry–Howard correspondence
-/
-- Proofs and algorithms are in one-to-one bijection.
variable {α β γ : Sort*} {p : ℕ → Sort*}

def algorithm_1 :
    α → β → α :=
  fun a _ ↦ a
-- #eval algorithm_1 5 "hello"

example (A B : Prop) : A → B → A := by
  intro a b
  exact algorithm_1 a b

def algorithm'_2 :
    α → (∀ n : ℕ, α → p n) → (∀ n : ℕ, p n) := by
    intro a
    intro h
    intro n
    apply h
    exact a


def algorithm_2 :
    α → (∀ n : ℕ, α → p n) → (∀ n : ℕ, p n) :=
  fun a h n ↦ h n a

example (A : Prop) (p : ℕ → Prop) :
    A → (∀ n : ℕ, A → p n) → (∀ n : ℕ, p n) := algorithm_2




def algorithm_3 :
    (α → β → γ) → (α → β) → (α → γ) :=
  fun abc ab a ↦ abc a (ab a)


-- #eval algorithm_3 (fun x y ↦ x + y) (fun x ↦ 2 * x) 3

example (A B C : Prop) : (A → B → C) → (A → B) → (A → C) := algorithm_3
