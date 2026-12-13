import Mathlib
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Util.Delaborators
import Lean.Elab.Tactic.Grind
import FormalisingMathematics2026.Meta

/-!
Copyright (c) 2026 Mirek Olšák
SPDX-License-Identifier: MIT

Adapted from `LeanTeaching/Lecture2_DependentTypes.lean` in
https://git.olsak.net/mirek/lean-teaching (see LICENSE-MIT).

-/

/-
We recommend the "Error Lens" extension in VS Code
to display output messages directly in the editor.
Otherwise, you need to put the cursor on a highlighted line
to see a message in the right panel.
-/

-- # Numbers

-- Like any modern programming language, Lean can work as a simple calculator.
-- #eval 2 + 2

-- We can also check out the output type of the expression, ℕ are non-negative integers
-- #check 2 + 2

-- Also subtract...
-- #eval 4 - 2

-- but wait, the output type is still non-negative
-- #check 4 - 2

-- ! Gotcha ! Subtracting naturals cannot go negative.
-- #eval 2 - 4
-- #check Nat.sub

-- If we want to subtract properly, we need to use at least integers
-- #eval (2 : ℤ) - (4 : ℤ)

-- It suffices to know that the output type is integers
-- #eval (2 - 4 : ℤ)

-- if you hower over `2`, and `4`, you will notice that Lean now
-- sees them as integers too. That is because Lean can force the types
-- both from bottom-up, and vice versa.

-- Division is similar
-- #eval (15 / 6 : ℕ)
-- #eval (15 / 6 : ℤ)
-- #eval (15 / 6 : ℚ)

-- Division is defined everywhere, including zero
-- #eval (2 / 0 : ℚ)

-- Warning: Real numbers are not really suited for calculation
-- #eval (15 / 6 : ℝ)
-- #eval (2 + 2 : ℝ)

-- If you really need them, Lean has Float's too, but they are mathematically ugly
-- #eval (15 / 6 : Float)

-- `String`s can be handy for printing
-- #eval s!"2 + 2 = {2 + 2}"
-- #check s!"2 + 2 = {2 + 2}"

-- We can also evaluate statements to be `True` / `False`
-- Lean's type for such statements is called `Prop`
-- #eval 2 < 3
-- #check 2 < 3

-- # Functions & recursion

-- We can define functions with the `def` keyword.
def myFunction (a b : ℤ) (e : ℕ) := a^e + b^e

-- In functional languages, function arguments do NOT belong to parentheses,
-- and are separated by spaces. So instead of
-- #eval myFunction(3, 4, 2)

-- we write
-- #eval myFunction (-3) 1 3

-- which is short for:
-- #eval (((myFunction (-3)) 1) 3)

-- `myFunction` takes arguments `ℤ`, `ℤ`, `ℕ`, and returns `ℤ`, as its type shows.
-- #check (myFunction)

-- Note that the right arrow is written with \r,
-- (although Lean understands the ASCII arrow `->` too)

-- Uncurrying would allow us to insist on using parantheses:
/-
Given a function `f : X × Y → Z`, then currying constructs a new function
`curry f := g : X → Y → Z` such that `g(x)(y) = f(x,y)` for `x` of type
`X` and `y` of type `Y`.

That is, `g` takes an argument of type `X` and returns a function of type
`Y → Z`.

Uncurrying is the reverse transformation.
-/

universe u
variable {X Y Z : Type u}

/-- Turn `f : X × Y → Z` into `curry f : X → Y → Z`. -/
def curry (f : X × Y → Z) : X → Y → Z :=
  fun x y ↦ f (x, y)

-- This is the defining equation `g(x)(y) = f(x, y)` from the notes.
example (f : X × Y → Z) (x : X) (y : Y) :
    curry f x y = f (x, y) := rfl

/-- Turn `g : X → Y → Z` into `uncurry g : X × Y → Z`. -/
def uncurry (g : X → Y → Z) : X × Y → Z :=
  fun p ↦ g p.1 p.2

example (g : X → Y → Z) (x : X) (y : Y) :
    uncurry g (x, y) = g x y := rfl

-- Currying and uncurrying undo each other:
example (f : X × Y → Z) : uncurry (curry f) = f := rfl
example (g : X → Y → Z) : curry (uncurry g) = g := rfl

-- We can define functions with the `def` keyword.
def myFunction_1 (a b : ℤ) (e : ℕ) := a^e + b^e
def uncurry_myFunction_1 : ℤ×ℤ → (ℕ → ℤ ):= uncurry myFunction_1

-- #check uncurry_myFunction_1
-- #eval uncurry_myFunction_1 (3, 4) 2

-- Functions can be also recursive
def factorial (n : ℕ) :=
  match n with
  | 0 => 1 -- 0! = 1
  | k+1 => n*(factorial k)

-- the same function with a bit more syntax sugar
def factorial_1 : ℕ → ℕ
| 0 => 1
| n@(k+1) => n*(factorial_1 k)

-- the same function with a bit more syntax sugar
def factorial_2 : ℕ → ℕ
| 0 => 1
| k+1 => (k+1)*(factorial_2 k)

-- using tactics
-- Tactics are used only to construct the function
-- They are not executed whenever we call the function.
def factorial_3 (n : ℕ) := by
  cases n with
  | zero => exact 1
  | succ k => exact (k+1) * (factorial_3 k)

-- #eval factorial 5
-- #eval factorial_1 5
-- #eval factorial_2 5
-- #eval factorial_3 5

-- however, not every recursive function is accepted by Lean...
-- def odd_kolatz_fun (n : ℕ) : ℕ :=
--   if n ≤ 1 then 1
--   else if Even n then (odd_kolatz_fun (n/2))
--   else (odd_kolatz_fun (3*n+1))

-- #eval odd_kolatz_fun 1
-- #check odd_kolatz_fun
-- #print odd_kolatz_fun

-- however, not every recursive function is accepted by Lean...
def odd_kolatz (n : ℕ) : Prop :=
  if n ≤ 1 then True
  else if Even n then ¬(odd_kolatz (n/2))
  else ¬(odd_kolatz (3*n+1))
  termination_by n
  decreasing_by
    · sorry
    · sorry

-- however, not every recursive function is accepted by Lean...
def rec_fun (n : ℕ) : Prop :=
  if n ≤ 1 then True
  else if Even n then ¬(rec_fun (n/2))
  else ¬(rec_fun (n/2))
  -- termination_by n
  -- decreasing_by
  -- · omega
  -- · omega

/-
(!) Every function in Lean must be guaranteed to terminate,
so we know it is well defined. That is why Lean failed to accept
the definition `odd_kolatz` above, as we would need to prove
the Kolatz conjecture to be sure it terminates.

Proving termination in Lean is more advanced for now,
we will get to it in later lectures.
-/

-- # Structures

-- we can pack several types into a structure like this
structure Foo where
  x : ℤ
  y : Prop
  f : ℕ → ℕ

-- then we have a few syntax sugars to build a structure
-- sequentially
def foo : Foo := ⟨42, True, fun x ↦ x+3⟩

-- #check (foo.f)

-- using keywords, and optionally extending an existing structure
def foo2 : Foo := {x := 5, y := True, f := fun x ↦ x+3}
def foo2' : Foo := {foo with x := 5}
-- #print foo2'

-- but everything boils down to calling a constructor `Foo.mk`
def foo3 : Foo := Foo.mk 41 False (foo.f)

-- #check (Foo.mk)
-- #print foo3

-- #check foo3
-- #check foo3.3
-- #check foo3.f

-- We can access the elements sequentially
-- #eval foo.1
-- #eval foo.3 5

-- # Object Oriented syntax

/-
Although Lean is a purely functional language, it borrows
certain syntax sugar from OO-languages.

Let's access the attribute `x` from `foo2 : Foo`.
The most standard way (in most programming languages) would be `foo2.x`
-/
-- #eval foo2.x

-- Or we ask the function `Foo.x` (this a functional approach)
-- #check (Foo.x)
-- #eval Foo.x foo2

/-
But in fact, the first way is just a syntax sugar for the second.
When parsing `foo2.x`, Lean notices `foo2` has type `Foo`, so it calls `Foo.x` on it.

We can even define a new function `Foo.z`
-/
def Foo.z (a : Foo) := 2 * a.x
-- and use it with the OO-syntax
-- #eval foo2.z
-- Here, Lean automatically finds the first argument of the correct type.

-- #check (List.map)
-- #eval List.map (fun x ↦ x^2) [1,2,3,4]
-- Functional programming syntax

-- #eval [1,2,3,4].map (fun x ↦ x^3)
-- OO programming syntax

/-
And that is not all! Because Lean can also determine the types from the top,
we can also avoid specifying the namespace in a function returning Foo
(if Lean knows the output type).
-/
def foo4 : Foo := .mk 41 False foo.f
--                 ^
--              `Foo.mk` -- Lean can see that the output type is `Foo`

-- # Inductive types

/-
The datatypes in functional languages are usually based on inductive types.
These are basically recursive option types.
* Every line corresponds to one of the options that the type can take.
* Every argument in that line is one data item stored in such option.
* The data items can refer again to the same type, creating a recursive structure.
Note that a `structure` is basically an inductive type with just a single line.

For example,
let's represent an arithmetical expression
with integers, addition, and multiplication.
-/
inductive Expr
| value (x : ℤ)
| plus (a b : Expr)
| times (a b : Expr)

def coolExpr : Expr := .plus (.times (.value 3) (.value 3)) (.value 1)
-- #eval coolExpr

-- inductive types are built for recursive functions running on them
def Expr.evaluate (e : Expr) : ℤ :=
  match e with
  | .value x => x
  | .plus a b => a.evaluate + b.evaluate
  | .times a b => a.evaluate * b.evaluate

-- #eval coolExpr.evaluate

/-
Exercise:
  Extend the `Expr` with a variable `X`, and implement
  * evaluation at an integer point,
  * formal derivative
  * `String` representation
  * some degree of simplification
-/

-- Also lists are built as inductive datatypes
inductive ListInt
| empty
| cons (a : ℤ) (l : ListInt)

inductive MyList (α : Type)
| empty
| cons (a : α) (l : List α)

-- Ctrl-click on `List` below to see the library definition
-- #check List
-- the Ctrl-clicking in VS Code is a very useful feature,
-- use it as much as you can.

/-
However, not every inductive type is accepted.
-/
-- inductive MyTree
-- | leaf (n : ℕ)
-- | split (left right : MyTree)
-- | func (f : MyTree → Prop)

/-
Why is this not possible?
* Mathematician's view:
  The cardinality of `MyTree → Prop` is strictly bigger then `MyTree`. For example,
  if `MyTree` was countable, `MyTree → Prop` would be uncountable.
  However, the constructor
  `MyTree.func` is supposed to inject `MyTree → Prop` into `MyTree` which cannot fit.
* Computer scientists's view:
  We could build yet again a non-terminating function as follows.
-/

-- We use keyword `unsafe` to circumvent Lean's checker
unsafe inductive MyTree2
| leaf (n : ℕ)
| split (left right : MyTree2)
| func (f : MyTree2 → Bool)

unsafe def preloop (tree : MyTree2) : Bool :=
  match tree with
  | .leaf _ => true
  | .split _ _ => true
  | .func f => !(f tree)

-- example : !true = false:= rfl

unsafe def MyTree2.loop : Bool := preloop (.func preloop)

-- Uncomment on your risk, non-terminating loop:
-- #eval MyTree2.loop

-- This would succeed: (finfunc intakes finite lists)
inductive MyTree'
| leaf (n : ℕ)
| split (left right : MyTree')
| finfunc (f : List (MyTree' × Prop))

-- ## Dependent Types
-- # Basic dependent example

-- Since Lean is a strictly typed language, we cannot output
-- a string in one case, and a number in the other case.
-- def poly_object (b : Bool) :=
--   match b with
--   | true => "poly"
--   | false => 42

-- Or can we...
def poly_object2 (b : Bool)
  : match b with
    | true => String
    | false => Nat
  := match b with
    | true => "poly"
    | false => 42

-- #eval poly_object2 true
-- #eval poly_object2 false

/-
As long as we specify the dependency, we actually can.

The same can be also done with `if` / `then` / `else`
but there, it is more finicky.
Do not worry if you don't understand exactly what is going on.
-/
def poly_object3 (b : Bool) : if b then String else Nat
  := if h : b then
    cast (by grind) "poly"
  else
    cast (by grind) 42

-- #eval poly_object3 true
-- #eval poly_object3 false

-- # Large Types

/-
Since Lean can define functions operating on types,
let's take a look at `iteratePow`. This function
builds the crazier type, the bigger `n` is.
Mathematically, the cardinality of `iteratePow n` is ℶₙ
-/

def iteratePow (n : ℕ) : Type :=
  match n with
  | 0 => ℕ
  | k+1 => (iteratePow k) → Prop

#check iteratePow 0
-- #reduce iteratePow 0
#full_reduce iteratePow 0

#check iteratePow 1
#full_reduce iteratePow 1

#check iteratePow 2
#full_reduce iteratePow 2

-- Now we can build some examples of such types.
def ip0 : iteratePow 0 := (42 : ℕ)
def ip1 : iteratePow 1 := fun n : ℕ ↦ n % 2 = 0
def ip2 : iteratePow 2 := fun f : (ℕ → Prop) ↦ (f 0 ∧ f 1) ∨ f 42

/-
Or put all the types constructed that way together.
There are two such basic constructions
* type sum (Sigma)
* type product (Pi).

A sum of types are all the `iteratePow n` disjointly sitting next to each other.
-/
def TypeSum := Σ n : ℕ, iteratePow n
-- def TypeSum_wrong := ∑ n : ℕ, iteratePow n

-- ! Gotcha !
-- We need the correct UTF-8 symbol
-- Σ = \S
-- Π = \P

-- NOT ∑ = \sum
-- ∏ = \prod
-- The \sum and \prod are used for arithmetics,
-- not for type manipulation.

-- In order to build an object of the sum-type,
-- we must first provide `n`, and
-- an element of the appropriate `iteratePow n`
def ts0 : TypeSum := ⟨ 0 , ip0 ⟩
def ts1 : TypeSum := ⟨1, ip1⟩
def ts2 : TypeSum := ⟨2, ip2⟩

-- In fact, it is nothing else than a dependent pair.
-- We could also write it with
-- a syntax for Cartesian product.
def TypeSum' := (n : ℕ) × iteratePow n

def ts0' : TypeSum' := ⟨ 0 , ip0 ⟩
def ts1' : TypeSum' := ⟨1, ip1⟩
def ts2' : TypeSum' := ⟨2, ip2⟩

-- Alternatively, we can build it using a `structure`
structure TypeSum2 where
  n : ℕ
  value : iteratePow n -- types can depend on previous items

def ts2_0 : TypeSum2 := ⟨0, ip0⟩
def ts2_1 : TypeSum2 := ⟨1, ip1⟩
def ts2_2 : TypeSum2 := ⟨2, ip2⟩
-- Note: `TypeSum` and `TypeSum2` are not identical

-- Lean won't accept `ts2_0`
-- when expecting an object of type `TypeSum`

-- def a : TypeSum := ts2_0

-- but they work the same way (are isomorphic).

/-
The product type could be imagined as an infinite-dimensional hypercube.
There are a few ways to look at it:
-/
-- It is an infinite product of all the `iteratePow n` for an `n : ℕ`.
def TypeProd := Π n : ℕ, iteratePow n
-- It is a function that takes `n`, and its output type is `iteratePow n`.
def TypeProd' := (n : ℕ) → iteratePow n
-- For every `n`, we choose some value from `iteratePow n`.
def TypeProd'' := ∀ (n : ℕ), iteratePow n

-- But all are just different syntax for the same underlying object.
-- #print TypeProd
-- #print TypeProd'
-- #print TypeProd''

-- If we want to build an object, we define a function
def typeProd : TypeProd := fun n ↦
  match n with
  | 0 => ip0 -- output 42
  | 1 => ip1 -- output
  | 2 => ip2 --
  | k+1 => (fun (_ : iteratePow k) ↦ True)

-- # A vector

/-
`iteratePow n` is a cool type demonstrating the strength of the language,
but it is not the most practical one.
So now, we will look at the ways of defining
a `VecInt n`, which is the type of all the tuples of integers
having exactly `n` elements.

Let's try to insert a natural number to the inductive definition of `ListNat`,
similarly as we could parametrize by a type `α` for a `List`.
-/

-- inductive VecIntW (l : ℕ) : Type
-- | empty : VecIntW 0      -- Lean doesn't like `VecIntW 0` here
-- | cons (a : ℤ) (v : VecIntW l) : VecIntW (l+1)

-- Varying the type argument is possible
-- but we need to write it a little differently
inductive VecInt : Nat → Type
| empty : VecInt 0
| cons {l : ℕ} (a : ℤ) (v : VecInt l) : VecInt (l+1)

-- Now, we can build a few vectors of size 0, 1, 2.
def vec0 : VecInt 0 := VecInt.empty
def vec1 : VecInt 1 := VecInt.cons 5 vec0  -- [5]
def vec2 : VecInt 2 := .cons 7 vec1  -- [7,5]

/-
Note about braced arguments:
You could see that the first argument `{l : ℕ}` of `cons`
is written in braces instead of parentheses.
This is yet another syntax-sugar trick.
In the background, the argument `l` is always passed.
However, another argument of `cons` is
`v : VecInt l`, which must match with `l`.

The arguments in braces are hidden.
They must be there to provide all necessary context,
but when we call `cons` Lean will automatically deduce `l`
from the type of `v`, and doesn't
expect user to specify it again.
User still can decide to fill all
arguments (including the hidden ones)
by writing `@VecInt.cons` instead of `VecInt.cons`
-/
-- #check VecInt.cons 13 vec2
-- #check @VecInt.cons 2 13 vec2
-- #check VecInt.cons (l := 1+1) 13 vec2

/-
Despite the theoretical beauty of building vectors this way,
there are some practical annoyances. The length is connected with
the vector too tightly, sometimes it would be practical to operate on lists
without caring about the length too much, and prove the length later.

Let's define a vector as a `List` with the given size.
This can be defined with the Subtype notation:
-/
def VecInt2 (n : ℕ) := { v : List Nat // v.length = n }

/-
To build a vector like that, we need to specify
* the underlying `List`
* a proof why the List has the length it is supposed to have.
  Since we haven't talked about proving yet, we just write `by grind`,
  which attempts to prove the statement using Lean's brute-force automation.
-/
def vec2_0 : VecInt2 0 := ⟨[], List.length_nil⟩
def vec2_1 : VecInt2 1 := ⟨[14], by grind⟩
def vec2_2 : VecInt2 2 := ⟨[14, 3], by grind⟩

-- def vec2_3 : VecInt2 3 := ⟨[14, 3], by grind⟩
-- proof fails if the length doesn't fit

-- We can extract both the value & the proof
-- by accessing the `val` and `property` fields.
#check vec2_2.val
#check vec2_2.property

-- As in any other structure, alternatively by index
#check vec2_2.1
#check vec2_2.2

/-
So a subtype is just a dependent pair again.
* The first element `val` is the underlying list.
* And the type of the second element depends on the first one,
  and provides a guarantee of the correct length.

We could write this as a `structure` again.
-/
structure VecInt3 (n : ℕ) where
  val : List Nat
  property : val.length = n

def vec3_0 : VecInt3 0 := ⟨[], by grind⟩
def vec3_1 : VecInt3 1 := ⟨[14], by grind⟩
def vec3_2 : VecInt3 2 := ⟨[14, 3], by grind⟩

/-
Exercise:
  Implement a recursive function `zeros`, that takes a natural number `n`,
  and returns a `VecInt` of `n` zeros. Try to implement it for all
  three `VecInt`s provided here.

  For the case of `VecInt2`, `VecInt3`, the `by grind` might fail,
  the way to make it work is to find the library way of building a constant
  `List` of `n` elements. Otherwise, you can fill the proof with `by sorry`.
-/

-- # Curry-Howard correspondence

/-
Notice that in the example structure `VecInt3`,
we treat a proposition `val.length = n` as if it was a type.

It turns out that propositions and types have so many things in common
that it is often useful to use the same machinery for them.

But first, let us establish how exactly we should think of
propositions in Lean:
* Every false proposition (such as `0 = 1`) represents an empty type
(so there is no object of that type).
* Every true proposition (such as `0 = 0`) represents a single-element type
  (proof irrelevance guarantees there all proofs are equal).
* All true propositions are equal to `True`, all false proposition equal to `False`
  (propositional extensionality).
* The type of all propositions is `Prop`, so `Prop` is a 2-element type.

-- Prop = {True, False}

Now, let us look at some examples of why types & propositions deserve common treatment.

## Function type is an implication

Imagine two types `α`, `β`. Then the type `α → β` is the type of all the
functions from `α` to `β`.
If you want to construct such a function, you start with writing
`def f := fun (a : α) ↦ ...`
where inside the `...`, you need to provide an element of type `β`,
and can use `a : α` for that.

The same happens for proving an implication `α → β`.
You get a certificate `a` that `α` is true, and
you need to produce a proof that `β` is true from `a : α`.

Also notice that the function type `α → β` is an empty type if and only if
`α` is non-empty, and `β` is empty,
which corresponds to the boolean evaluation of implication.
-/
example : ℕ → ℕ := fun (n : ℕ) ↦ n -- building a function
def id_example : ℕ → ℕ := id
#check id_example

example (A : Prop) : A → A := fun (a : A) ↦ a -- proving that implication is reflexive

theorem ref_example (A : Prop) : A → A := by
  rw [imp_self]
  exact True.intro

#check ref_example

-- function application is the "modus ponens" rule:
-- if we know `A → B`, and `A`, we can deduce `B`
example (A B : Prop) (ab : A → B) (a : A) : B := ab a

-- Note: the keyword `example ...` is an anonymous definition,
-- it has the same syntax as `def anon_def ...` but is not stored.

/-
## Logical connectives

The logical AND, `a ∧ b` works the same an ordered pair `α × β`.
Although Lean uses different symbols, its function is essentially the same.
Ignore the `.{0,0}` for now, these are universe levels for higher generality.
-/
-- #check Prod.{0,0}
-- #check (And)

-- Note: `trivial` is the proof that the constant `True` is true :-).
-- #check Prod.mk 1 2
-- #check And.intro trivial trivial

-- first element of a pair
-- #check @Prod.fst.{0,0}
-- #check @And.left

-- second element of a pair
-- #check @Prod.snd.{0,0}
-- #check @And.right

/-
Similarly, logical OR, `a ∨ b`, is almost like the disjoint union of
two types `α ⊕ β`.
The main difference is that the disjoint union always carries
with it the information if it comes from the left,
or right type (even if they are both non-empty).
Logical OR hides this information due to proof irrelevance.
-/
-- #check Sum.{0,0}
-- #check (Or)

-- building by providing the left case
-- #check @Sum.inl.{0,0}
-- #check @Or.inl

-- building by providing the right case
-- #check @Sum.inr.{0,0}
-- #check @Or.inr

-- Elimination is a case-split with a given output type `γ` / `c`,
-- and a way to reach the output type from both cases.
#check @Sum.elim.{0,0,1}
#check @Or.elim

/-
## Quantifiers

As already mentioned, Lean doesn't distinguish between `Π`, and `∀`.
-/

-- A claim that a certain proposition holds for every `n : ℕ`
#check ∀ n : ℕ, n + 5 = 5 + n

-- A composed type that gives a `VecInt n` for every `n : ℕ`
#check ∀ n : ℕ, VecInt n

/-
Similarly like logical OR,
the existential quantifier is almost like a type sum Σ / subtype.
-/
def subtype_example : {n : ℕ // n % 3 = 1 ∧ n % 5 = 1} := ⟨16, by grind⟩
lemma ex_example : ∃ n : ℕ, n % 3 = 1 ∧ n % 5 = 1 := ⟨16, by grind⟩

-- lemma ex_example' : ∃ n : ℕ, n % 3 = 1 ∧ n % 5 = 1 := by
--   use 16



/-
Again there is the crucial difference compared to a subtype.
An existential quantifier hides the original concrete element
(to keep proof irrelevance).
We must be able to extract the `16` back from a subtype,
but there is no way to extract it back from the existential proof.
-/

-- This is a 4-element type
#check Σ _x : Bool, {n : ℕ | n ≤ 1}
-- This is a 2-element type
#check {_x : Bool // ∃ n : ℕ, n ≤ 1}
-- This is a single-element type, a true proposition:
#check ∃ (_x : Bool) (n : ℕ), n ≤ 1

/-
! Tip !

Existential quantifier can be also used to build a dependent AND.
Consider the following statement
-/
-- #check ∃ l : List Nat, l.length > 3 ∧ l[3] = 7

-- Lean fails to validate `l[3]` because it doesn't see `l.length > 3` at that position
-- Using ∃ instead of ∧ succeeds! (it looks a little weird but the meaning is the same)
-- #check ∃ l : List Nat, ∃ h : l.length > 3, l[3] = 7


/-
Exercise:
Write explicit proof terms (functions) to the following statements.
Do not use library theorems.
-/
example (A B : Bool) : A → B → A := fun a _ ↦ a
example (A : Prop) (p : ℕ → Prop) : A → (∀ n : ℕ, A → p n) → (∀ n : ℕ, p n) := fun a h n ↦ h n a
example (A B C : Prop) : (A → B → C) → (A → B) → (A → C) := fun abc ab a ↦ abc a (ab a)

-- # Prop vs. Bool
/-
At the beginning, we used `Bool`, otherwise we use `Prop`
for boolean statements / propositions.
So what is the difference?
For basic users, there is almost no difference,
they are both 2-element types representing true / false values,
and Lean can convert `Prop` to `Bool`, and vice versa (if not, you need to add
`open scoped Classical`), so feel free to use `Prop` almost everywhere.

The difference comes from
* computation
* background theory

`Bool` is explicitly defined as an inductive type with two options
`true`, and `false`. You should think of it really as a bit stored somewhere in the computer,
it is very easy to case-split on a `Bool`, that is why we used it at the top.
-/
-- #print Bool
/-

On the other hand, `Prop` is an abstract type representing any math statement.
Yes, Lean axiomatically forces that there are only two `Prop`s, and that it is possible
to case-split on any `Prop` but that doesn't mean that the split is always possible in practice.

You can define a value that case-splits on the truth value of Fermat's Last Theorem,
-/
open scoped Classical in -- puts axiomatic decidability into default context
noncomputable -- leaves Lean in peace that the case-split doesn't have an implementation
def flt_split : ℕ :=
  if ∀ a b c n : ℕ, a > 0 → b > 0 → n ≥ 3 → a^n + b^n ≠ c^n
  then 42
  else 0

/-
However, you (understandably) cannot compute such value
-/
-- #eval flt_split
-- And you can check that is uses the Axiom of Choice `Classical.choice`
-- #print axioms flt_split

/-
If we didn't want to use such axiom,
we would be left with so called intuistionistic logic,
which cannot prove some basic boolean facts such as
-/
-- #check Classical.not_not
-- #check Classical.em

-- They could be proved if we knew that the proposition was decidable
-- #check Decidable.not_not
-- #check Decidable.em

-- We didn't get to typeclasses yet but in short, `[Decidable p]`
-- means that Lean's automation can find an algorithm deciding the truth
-- value of `p`.

/-
There are basic operations on both `Prop` & `Bool` with different syntax.

`Bool` uses computer-science like syntax, whereas `Prop` uses math notation.
-/

-- negation
-- #check (fun a ↦ ¬a)
-- #check (fun a ↦ !a)

-- and
-- #check (fun a b ↦ a ∧ b)
-- #check (fun a b ↦ a && b)

-- or
-- #check (fun a b ↦ a ∨ b)
-- #check (fun a b ↦ a || b)

-- equality
-- #check (fun a b : ℕ ↦ a = b)
-- #check (fun a b : ℕ ↦ a == b)

-- `Prop` constants are uppercase, they are like `Type`s after all
-- #check True
-- #check False

-- `Bool`s are lowercase
-- #check true
-- #check false

-- Coercion from Bool to Prop is easy: b ↦ (b = true : Prop)
-- #check boolToProp

-- Coercion from Prop to Bool requires decidability of the statement in question:
-- p ↦ (decide p : Bool)
-- #check decPropToBool

theorem theorem_1 (A B : Bool) : A → B → A := fun a _ ↦ a
-- #check @theorem_1

-- The following does not work.
-- def b₁ : Bool := decide (∀ n : ℕ, n + 0 = n)

open Classical in
noncomputable
def b₂ : Bool := decide (∀ n : ℕ, n + 0 = n)
-- #print axioms b₂

theorem b₂_true : b₂ = true := by
  rw [b₂]
  have statement : (∀ n : ℕ, n + 0 = n) = True := by
    apply eq_true
    simp only [add_zero]
    simp only [implies_true]
  simp only [statement]
  exact decide_true instDecidableTrue
-- #print axioms b₂_true

-- We can avoid Axiom of Choice for this statement:
theorem statement_true : ∀ n : ℕ, n + 0 = n := by
  intro n
  rfl
-- #print axioms statement_true

instance : Decidable (∀ n : ℕ, n + 0 = n) := isTrue statement_true

def b₃ : Bool := decide (∀ n : ℕ, n + 0 = n)

-- behind the scenes
def b₄ : Bool := (decPropToBool (∀ n : ℕ, n + 0 = n)).coe
-- #print axioms b₃
-- #check decPropToBool
--   p ↦ (decide p : Bool)

-- or Lean can do it automatically:
def b₅ : Bool := ∀ n : ℕ, n + 0 = n
-- #print axioms b₅

open Classical in
noncomputable
def goldbach_boolian : Bool :=
  decide (∀ n, 2 < n → Even n → ∃ p q, p.Prime ∧ q.Prime ∧ p + q = n)

theorem goldbach_true : goldbach_boolian = true := sorry

/- ----------------------------- -/

-- also worth mentioning that `if / then / else` expects a `Prop`
-- #check ite
-- if you give it a `Bool`, Lean will insert a coercion from Bool to Prop.

-- This coercion is not visible as an arrow in the goal state, because
-- the arrow `↑` is shown only for coercions that are named functions and marked
-- with the attribute `@[coe]`, for example `Nat.cast : ℕ → ℤ`.
-- #check Nat.cast
-- #check ite

def ite_Bool : ℕ → ℕ → ℕ := by
  have this := @ite ℕ true
  simp only at this
  exact @this instDecidableTrue

-- #check ite_Bool

-- If true then 2, else 1
-- Evaluates to 2
-- #eval ite_Bool 2 1
