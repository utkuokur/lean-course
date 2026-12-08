/-!
# Extra exercises: combined Sheet 1 — solutions

The six original sheets are kept in numerical order. Each sheet has its
own namespace so that declarations with the same name do not conflict.
-/


-- ----------------------------------------------------------------------------
-- Part 1: 01_PropositionalLogicAndFunctions
-- ----------------------------------------------------------------------------

namespace Sheet1.Part01

/- Computer exercise sheet 1 -/


-- Exercise 1

-- Replace each 'sorry' by a tactics proof completing all goals or a term of the given type.

section

variable (A B C : Prop)

example : A → A := by
  intro h
  exact h

example : A → A :=
  λ (h : A) ↦ h

example : A → A :=
  fun (h : A) => h

theorem theorem_1 (h : A → B) (h' : B → C) : A → C := by
  intro x
  apply h'
  apply h
  exact x

example (h : A → B) (h' : B → C) : A → C := by
  intro x
  have y : B := by
    apply h
    exact x
  apply h'
  exact y

example (h : A → B) (h' : B → C) : A → C :=
  λ (x : A) ↦ h' (h x)

end


-- Exercise 2

-- Replace each 'sorry' by a tactics proof completing all goals or a term of the given type.

section

variable (A B C : Prop)


example (h : A ∧ B) : B ∧ A := by
  apply And.intro
  . apply @And.right A
    exact h
  . apply And.left
    exact h

example (h : A ∧ B) : B ∧ A :=
  And.intro (And.right h) (And.left h)

-- #check Iff.intro



example : A ∧ B ↔ B ∧ A := by
  apply Iff.intro
  . intro h
    apply And.intro
    . apply And.right
      exact h
    . apply And.left
      exact h
  . intro h
    apply And.intro
    . apply And.right
      exact h
    . apply And.left
      exact h

example : A ∧ B ↔ B ∧ A := by
  constructor
  -- . sorry
  -- . sorry

  . intro h
    apply And.intro
    . apply And.right
      exact h
    . apply And.left
      exact h
  . intro h
    apply And.intro
    . apply And.right
      exact h
    . apply And.left
      exact h



example (h : A ∧ B) : B ∨ A := by
  apply Or.intro_left
  apply And.right
  exact h

example (h : A ∧ B) : B ∨ A := by
  constructor!
  apply And.right
  exact h




theorem this_fact (h : A ∧ B) : B ∧ A :=
  And.intro (And.right h) (And.left h)

example : A ∧ B ↔ B ∧ A := by
  apply Iff.intro
  . intro h
    apply this_fact
    exact h
  . intro h
    apply this_fact
    exact h

example : A ∧ B ↔ B ∧ A :=
  Iff.intro (λ (h : A ∧ B) ↦ And.intro (And.right h) (And.left h)) (λ (h : B ∧ A) ↦ And.intro (And.right h) (And.left h))

example : A ∧ B ↔ B ∧ A :=
  Iff.intro (this_fact A B) (this_fact B A)

example (h : A ∨ B) : B ∨ A := by
  apply Or.elim h
  . intro x
    apply Or.inr
    exact x
  . intro y
    apply Or.inl
    exact y

example (h : A ∨ B) : B ∨ A :=
  Or.elim h (λ (x : A) ↦ Or.inr x) (λ (y : B) ↦ Or.inl y)

end


-- Exercise 3 (solutions)

section

variable {A B C : Prop}

theorem tm_1 : A ∧ B → C ↔ A → B → C := by
  constructor
  · intro x y z
    apply x
    exact ⟨y, z⟩
  · intro h x
    exact h x.1 x.2

example : A ∧ B → C ↔ A → B → C :=
  ⟨fun h a b => h ⟨a, b⟩, fun h p => h p.1 p.2⟩

example (h : A) : ¬¬ A := by
  intro hna
  exact hna h

example (h : A) : ¬¬ A :=
  fun hna => hna h

example (h : ¬ A ∧ ¬ B) : ¬ (A ∨ B) := by
  intro hab
  cases hab with
  | inl ha => exact h.1 ha
  | inr hb => exact h.2 hb

example (h : ¬ A ∧ ¬ B) : ¬ (A ∨ B) :=
  fun hab => Or.elim hab h.1 h.2

example (h : ¬ (A ∨ B)) : ¬ A ∧ ¬ B := by
  constructor
  · intro ha
    exact h (Or.inl ha)
  · intro hb
    exact h (Or.inr hb)

example (h : ¬ (A ∨ B)) : ¬ A ∧ ¬ B :=
  ⟨fun ha => h (Or.inl ha), fun hb => h (Or.inr hb)⟩

example : A → B → A := by
  intro a _
  exact a

example : A → B → A :=
  fun a _ => a

end

-- Exercise 4 (solution)

section

universe u

-- `Prop = Sort 0`, while `Type u = Sort (u + 1)`.
-- Thus every `Type u` itself lives one universe higher, avoiding `Type : Type`.
-- #check Prop
-- #check Type
-- #check Sort u
-- #check (Prop : Type)
-- #check (Type u : Type (u + 1))

end

-- Exercise 5 (solutions)

namespace Hidden

def id (α : Type) : α → α :=
  fun x => x

variable {α β γ : Type}

def comp (f : α → β) (g : β → γ) : α → γ :=
  fun x => g (f x)

-- #check id
-- #check id α
-- #check comp

variable (f : α → β) (g : β → γ)

-- #check comp f g

end Hidden

end Sheet1.Part01


-- ----------------------------------------------------------------------------
-- Part 2: 02_QuantifiersAndDependentTypes
-- ----------------------------------------------------------------------------

namespace Sheet1.Part02

/- Computer exercise sheet 2 -/


-- Exercise 1

-- Replace each 'sorry' by a tactics proof completing all goals or a term of the given type.

section

example : True := by
  apply True.intro

example : True :=
  True.intro

example (A : Prop) : False → A := by
  intro h
  apply False.elim
  exact h

example (A : Prop) : False → A :=
  λ (h : False) => False.elim h

example (A : Prop) : A → A := by
  intro h
  exact h

example (A : Prop) : A → A :=
  λ (h : A) => h

example : ∀ (A : Prop), A → A := by
  intro A
  intro h
  exact h

example : ∀ (A : Prop), A → A :=
  λ (A : Prop) => λ (h : A) => h

example : ∃ (A : Prop), True → A := by
  apply Exists.intro
  intro h
  exact h

example : ∃ (A : Prop), True → A :=
  Exists.intro True (λ (h : True) => h)

example : ∃ (A : Prop), A → False := by
  refine ⟨False, ?_⟩
  intro h
  exact h

example : ∃ (A : Prop), A → False :=
  ⟨False, fun h => h⟩

example (A B : Type) (P : A → B → Prop) (h : ∃ (x : A), ∀ (y : B), P x y) : ∀ (y : B), ∃ (x : A), P x y := by
  apply Exists.elim h
  intro ha
  intro h'
  intro hb
  apply Exists.intro
  apply h'

example (A B : Type) (P : A → B → Prop) (h : ∃ (x : A), ∀ (y : B), P x y) : ∀ (y : B), ∃ (x : A), P x y :=
  fun y => Exists.elim h (fun x hx => ⟨x, hx y⟩)

end


-- Exercise 2 (solution)

section

theorem implies_doubleNegation (A : Prop) : A → ¬¬ A :=
  fun hA hnotA => hnotA hA

end


-- Exercise 3 (solutions)

section

universe u

-- #check Sigma.mk
-- #check @Sigma.mk

-- A pointed type in the ambient universe.
def natPointedType : Σ (A : Type), A :=
  ⟨Nat, 0⟩

-- In the context `A : Type`, an arbitrary `A` need not have an element.
-- Given an element `a`, however, `(A, a)` is a pointed type.
def pointedType (A : Type) (a : A) : Σ (X : Type), X :=
  ⟨A, a⟩

end


-- Exercise 4 (solutions)

example (α : Type) (β : α → Type) : (x : α) → β x → Σ (y : α), β y := by
  intro x h
  exact ⟨x, h⟩

example (α β γ : Type) : (α × β → γ) → (α → β → γ) := by
  intro f y z
  exact f ⟨y, z⟩

example (α β γ : Type) : (α → β → γ) → (α × β → γ) := by
  intro f ⟨y, z⟩
  exact f y z

example (α β γ : Type) : (α → β → γ) → (α × β → γ) :=
  fun f p => Prod.casesOn p f

-- #check Prod.rec

end Sheet1.Part02


-- ----------------------------------------------------------------------------
-- Part 3: 03_ProofTermsAndTypeFamilies
-- ----------------------------------------------------------------------------

namespace Sheet1.Part03

/- Computer exercise sheet 3: proof terms and type families — solutions -/

-- Exercise 1

section

variable (A B C : Prop)

example : A → A :=
  fun h => h

example : A → B → A :=
  fun h _ => h

example : (A → B → C) → (A → B) → A → C :=
  fun f g a => f a (g a)

example : ¬ A → A → B :=
  fun hna ha => False.elim (hna ha)

-- #check False.rec

example : (A → ¬ A) → ¬ A :=
  fun f a => f a a

end

-- Exercise 2

section

variable (B : Unit ⊕ Unit → Type)

-- #check Unit
-- #check (() : Unit)
-- #check Sum.inl
-- #check Sigma.rec
-- #check Sum.rec
-- #check Prod.rec

example : (Σ (a : Unit ⊕ Unit), B a) → (B (Sum.inl ())) ⊕ (B (Sum.inr ())) :=
  fun p =>
    match p with
    | ⟨Sum.inl (), b⟩ => Sum.inl b
    | ⟨Sum.inr (), b⟩ => Sum.inr b

example : (B (Sum.inl ())) ⊕ (B (Sum.inr ())) → Σ (a : Unit ⊕ Unit), B a :=
  fun h =>
    match h with
    | Sum.inl b => ⟨Sum.inl (), b⟩
    | Sum.inr b => ⟨Sum.inr (), b⟩

example : ((a : Unit ⊕ Unit) → B a) → (B (Sum.inl ())) × (B (Sum.inr ())) :=
  fun f => ⟨f (Sum.inl ()), f (Sum.inr ())⟩

example : (B (Sum.inl ())) × (B (Sum.inr ())) → (a : Unit ⊕ Unit) → B a :=
  fun p a =>
    match a with
    | Sum.inl () => p.1
    | Sum.inr () => p.2

end

-- Exercise 3

section

def PointedType : Type 1 := Σ (A : Type), A

def Magma : Type 1 := Σ (A : Type), A → A → A

def PointedMagma : Type 1 := Σ (A : Type), A × (A → A → A)

def unitPointedType : PointedType :=
  ⟨Unit, ()⟩

def natPointedType : PointedType :=
  ⟨Nat, 0⟩

def natAddMagma : Magma :=
  ⟨Nat, Nat.add⟩

def boolAndMagma : Magma :=
  ⟨Bool, fun a b => a && b⟩

def natPointedMagma : PointedMagma :=
  ⟨Nat, ⟨0, Nat.add⟩⟩

def boolPointedMagma : PointedMagma :=
  ⟨Bool, ⟨false, fun a b => a || b⟩⟩

end

-- Exercise 4

section

-- Every bundled structure has an underlying type.
def pointedTypeCarrier (p : PointedType) : Type := p.1

def magmaCarrier (m : Magma) : Type := m.1

def pointedMagmaCarrier (m : PointedMagma) : Type := m.1

-- A pointed magma forgets either its operation or its distinguished point.
def pointedMagmaToPointedType (m : PointedMagma) : PointedType :=
  ⟨m.1, m.2.1⟩

def pointedMagmaToMagma (m : PointedMagma) : Magma :=
  ⟨m.1, m.2.2⟩

-- Conversely, an operation on the carrier of a pointed type makes it a pointed magma.
def pointedTypeWithOperation (p : PointedType) (op : p.1 → p.1 → p.1) : PointedMagma :=
  ⟨p.1, ⟨p.2, op⟩⟩

end

end Sheet1.Part03


-- ----------------------------------------------------------------------------
-- Part 4: 04_InductiveTypesAndRecursion
-- ----------------------------------------------------------------------------

namespace Sheet1.Part04

/- Computer exercise sheet 4: inductive types and recursion — solutions -/

-- Exercise 1

namespace Hidden

inductive MyNat
  | zero : MyNat
  | succ : MyNat → MyNat
  deriving Repr

-- #check MyNat
-- #check MyNat.zero
-- #check MyNat.succ
-- #check MyNat.rec

-- Addition recurses on the first argument.
def add : MyNat → MyNat → MyNat
  | MyNat.zero, n => n
  | MyNat.succ m, n => MyNat.succ (add m n)

example : MyNat → MyNat → MyNat :=
  add

def two : MyNat :=
  MyNat.succ (MyNat.succ MyNat.zero)

#eval add two two

end Hidden

-- Exercise 2

section

inductive Two
  | zero : Two
  | one : Two
  deriving Repr

-- #check Two.rec

def f : Two → Unit ⊕ Unit
  | Two.zero => Sum.inl ()
  | Two.one => Sum.inr ()

def g : Unit ⊕ Unit → Two
  | Sum.inl () => Two.zero
  | Sum.inr () => Two.one

#eval f (g (Sum.inl ()))
#eval f (g (Sum.inr ()))
#eval g (f Two.zero)
#eval g (f Two.one)

end

-- Exercise 3

section

-- #check (0 : Nat)
-- #check Nat.succ

-- A recursive formulation of less-than-or-equal on natural numbers.
def Leq : Nat → Nat → Prop
  | 0, _ => True
  | Nat.succ _, 0 => False
  | Nat.succ m, Nat.succ n => Leq m n

theorem leq_of_succ_leq_succ {m n : Nat} (h : Leq (Nat.succ m) (Nat.succ n)) : Leq m n :=
  h

theorem Leq.refl : ∀ (n : Nat), Leq n n := by
  intro n
  induction n with
  | zero => trivial
  | succ _ ih => exact ih

theorem Leq.trans : ∀ {m n p : Nat}, Leq m n → Leq n p → Leq m p := by
  intro m
  induction m with
  | zero =>
      intro n p _ _
      trivial
  | succ m ih =>
      intro n p hmn hnp
      cases n with
      | zero => exact False.elim hmn
      | succ n =>
          cases p with
          | zero => exact False.elim hnp
          | succ p => exact ih hmn hnp

end

-- Exercise 4

namespace Hidden

inductive List
  | nil : List
  | cons : Nat → List → List
  deriving Repr

def conc : List → List → List
  | List.nil, ys => ys
  | List.cons x xs, ys => List.cons x (conc xs ys)

def reverse : List → List
  | List.nil => List.nil
  | List.cons x xs => conc (reverse xs) (List.cons x List.nil)

#eval reverse (List.cons 1 (List.cons 2 (List.cons 3 List.nil)))

end Hidden

end Sheet1.Part04


-- ----------------------------------------------------------------------------
-- Part 5: 05_EqualityAndInduction
-- ----------------------------------------------------------------------------

namespace Sheet1.Part05

/- Computer exercise sheet 5: equality and induction — solutions -/

-- Exercise 1

section

-- #check rfl
-- #check Eq.symm
-- #check Eq.trans
-- #check congrArg

variable (A B : Type)
variable (x y z w : A)

example : x = y → y = x :=
  Eq.symm

example : x = y → y = z → x = z :=
  fun hxy hyz => Eq.trans hxy hyz

example : x = y → x = z → y = z :=
  fun hxy hxz => Eq.trans (Eq.symm hxy) hxz

variable (f : A → B)

example : x = y → f x = f y :=
  congrArg f

example : x = y → x = z → f y = f z :=
  fun hxy hxz => congrArg f (Eq.trans (Eq.symm hxy) hxz)

end

-- Exercise 2

namespace Hidden

inductive MyNat
  | zero : MyNat
  | succ : MyNat → MyNat

def add : MyNat → MyNat → MyNat :=
  fun m =>
    match m with
    | MyNat.zero => fun n => n
    | MyNat.succ m' => fun n => MyNat.succ (add m' n)

theorem myAddZero : ∀ (m : MyNat), add m MyNat.zero = m :=
  fun m =>
    MyNat.rec (motive := fun m => add m MyNat.zero = m)
      rfl
      (fun _ ih => congrArg MyNat.succ ih)
      m

theorem myAddSucc : ∀ (m n : MyNat), add m (MyNat.succ n) = MyNat.succ (add m n) :=
  fun m n =>
    MyNat.rec (motive := fun m => add m (MyNat.succ n) = MyNat.succ (add m n))
      rfl
      (fun _ ih => congrArg MyNat.succ ih)
      m

theorem myAddComm : ∀ (m n : MyNat), add m n = add n m :=
  fun m n =>
    MyNat.rec (motive := fun m => add m n = add n m)
      (Eq.symm (myAddZero n))
      (fun _ ih => Eq.trans (congrArg MyNat.succ ih) (Eq.symm (myAddSucc n _)))
      m

end Hidden

-- Exercise 3

section

theorem succ_eq_succ_of_eq {m n : Nat} (h : m = n) : Nat.succ m = Nat.succ n :=
  congrArg Nat.succ h

def pred : Nat → Nat
  | Nat.zero => 0
  | Nat.succ n => n

theorem pred_succ (n : Nat) : pred (Nat.succ n) = n :=
  rfl

-- A nonzero natural number is a successor, and predecessor undoes that successor.
theorem succ_pred_of_ne_zero : ∀ (n : Nat), n ≠ 0 → Nat.succ (pred n) = n
  | 0, h => False.elim (h rfl)
  | Nat.succ _, _ => rfl

end

-- Exercise 4

section

inductive Tree (α : Type)
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α

-- The induction operator has one motive and one minor premise per constructor.
-- #check Tree.rec

end

end Sheet1.Part05


-- ----------------------------------------------------------------------------
-- Part 6: 06_AlgebraicStructuresAndOrderRelations
-- ----------------------------------------------------------------------------

namespace Sheet1.Part06

/- Computer exercise sheet 6: algebraic structures and order relations — solutions -/

-- Exercise 1

section

-- #check rfl
-- #check Eq.symm
-- #check Eq.trans
-- #check congrArg
-- #check congrFun
-- #check congr
-- #check Nat.add_assoc
-- #check Nat.add_comm

def isEven (n : Nat) : Prop :=
  ∃ k : Nat, n = 2 * k

theorem isEven_add {m n : Nat} (hm : isEven m) (hn : isEven n) : isEven (m + n) :=
  match hm, hn with
  | ⟨k, hk⟩, ⟨l, hl⟩ =>
      ⟨k + l,
        calc
          m + n = 2 * k + 2 * l := by rw [hk, hl]
          _ = 2 * (k + l) := (Nat.mul_add 2 k l).symm⟩

end

-- Exercise 2

namespace Hidden

-- #check Sigma
-- #check Exists

structure Group where
  carrier : Type
  mul : carrier → carrier → carrier
  one : carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

-- The one-element type forms the trivial group.
def unitGroup : Group where
  carrier := Unit
  mul := fun _ _ => ()
  one := ()
  inv := fun _ => ()
  mul_assoc := by intros; rfl
  one_mul := by intros; rfl
  mul_one := by intros; rfl
  inv_mul := by intros; rfl
  mul_inv := by intros; rfl

end Hidden

-- Exercise 3

section

structure PartiallyOrderedType where
  carrier : Type
  le : carrier → carrier → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b

-- Every type carries the discrete partial order, in which order means equality.
def discretePartialOrder (P : Type) : PartiallyOrderedType where
  carrier := P
  le := fun a b => a = b
  refl := fun _ => rfl
  trans := by
    intro a b c hab hbc
    exact Eq.trans hab hbc
  antisymm := by
    intro a b hab _
    exact hab

end

-- Exercise 4

section

-- #check Eq.propIntro
-- #check Eq.mp
-- #check Eq.mpr

-- The forward direction is propositional extensionality; equality gives the reverse.
theorem iff_eq (A B : Prop) : (A ↔ B) ↔ A = B := by
  constructor
  · intro h
    exact propext h
  · intro h
    cases h
    exact Iff.rfl

end

end Sheet1.Part06
