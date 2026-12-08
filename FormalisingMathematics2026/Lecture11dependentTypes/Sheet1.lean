/-!
# Extra exercises: combined Sheet 1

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
  sorry

example : A → A :=
  sorry

example : A → A :=
  sorry

theorem theorem_1 (h : A → B) (h' : B → C) : A → C := by
  sorry

example (h : A → B) (h' : B → C) : A → C := by
  sorry

example (h : A → B) (h' : B → C) : A → C :=
  sorry

end

-- Exercise 2
-- Replace each 'sorry' by a tactics proof completing all goals or a term of the given type.

section

variable (A B C : Prop)


example (h : A ∧ B) : B ∧ A := by
  sorry

example (h : A ∧ B) : B ∧ A :=
  sorry

#check Iff.intro

example : A ∧ B ↔ B ∧ A := by
  sorry

example : A ∧ B ↔ B ∧ A := by
  sorry

example (h : A ∧ B) : B ∨ A := by
  sorry

example (h : A ∧ B) : B ∨ A := by
  sorry




theorem this_fact (h : A ∧ B) : B ∧ A :=
  sorry

example : A ∧ B ↔ B ∧ A := by
  sorry

example : A ∧ B ↔ B ∧ A :=
  sorry

example : A ∧ B ↔ B ∧ A :=
  sorry

example (h : A ∨ B) : B ∨ A := by
  sorry

example (h : A ∨ B) : B ∨ A :=
  sorry

end


-- Exercise 3

-- Replace each 'sorry' by a tactics proof completing all goals or a term of the given type. Give more examples from propositional logic and prove them both ways.

section

variable {A B C : Prop}

theorem tm_1 : A ∧ B → C ↔ A → B → C := by
  sorry



-- #print tm_1

example : A ∧ B → C ↔ A → B → C :=
  sorry

example (h : A) : ¬¬ A := by
  sorry

example (h : A) : ¬¬ A :=
  sorry

example (h : ¬ A ∧ ¬ B) : ¬ (A ∨ B) := by
  sorry

example (h : ¬ A ∧ ¬ B) : ¬ (A ∨ B) :=
  sorry

example (h : ¬ (A ∨ B)) : ¬ A ∧ ¬ B := by
  sorry

example (h : ¬ (A ∨ B)) : ¬ A ∧ ¬ B :=
  sorry

example : A → B → A := by
  sorry

example : A → B → A :=
  sorry


end


-- Exercise 4

-- Using '#check', explore how Lean deals with the type of all types situation. What does 'universe u' do? What is the relationship between types and sorts?

section



end


-- Exercise 5

-- Replace each 'sorry' with a term of the given type. Check the types of 'id', 'id α' for a type α, 'comp', and 'comp f g' for types α, β and γ, and f : α → β and g : β → γ.

namespace Hidden

def id (α : Type) : α → α :=
  sorry

variable {α β γ : Type}

def comp (f : α → β) (g : β → γ) : α → γ :=
  sorry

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
  sorry

example : True :=
  sorry

example (A : Prop) : False → A := by
  sorry

example (A : Prop) : False → A :=
  sorry

example (A : Prop) : A → A := by
  sorry

example (A : Prop) : A → A :=
  sorry

example : ∀ (A : Prop), A → A := by
  sorry

example : ∀ (A : Prop), A → A :=
  sorry

example : ∃ (A : Prop), True → A := by
  sorry

example : ∃ (A : Prop), True → A :=
  sorry

example : ∃ (A : Prop), A → False := by
  sorry

example : ∃ (A : Prop), A → False :=
  sorry

example (A B : Type) (P : A → B → Prop) (h : ∃ (x : A), ∀ (y : B), P x y) : ∀ (y : B), ∃ (x : A), P x y := by
  sorry

example (A B : Type) (P : A → B → Prop) (h : ∃ (x : A), ∀ (y : B), P x y) : ∀ (y : B), ∃ (x : A), P x y :=
  sorry

end


-- Exercise 2

-- Formalize the statement 'Every proposition implies its double negation' as a type and prove it by defining a term of the corresponding type.

section



end


-- Exercise 3

section

universe u

-- Check the type of the term 'Sigma.mk'.



-- Terms of Σ (A : Type), A are called 'pointed types'. Give an example of a pointed type in the context 'A : Type'.

variable (A : Type)



end


-- Exercise 4

-- Replace each 'sorry' by a tactics proof completing all goals or a term of the given type.

example (α : Type) (β : α → Type) : (x : α) → β x → Σ (y : α), β y := by
  sorry

example (α β γ : Type) : (α × β → γ) → (α → β → γ) := by
  sorry

example (α β γ : Type) : (α → β → γ) → (α × β → γ) := by
  sorry

noncomputable
example (α β γ : Type) : (α → β → γ) → (α × β → γ) := by
  sorry


#check Prod.rec

end Sheet1.Part02


-- ----------------------------------------------------------------------------
-- Part 3: 03_ProofTermsAndTypeFamilies
-- ----------------------------------------------------------------------------

namespace Sheet1.Part03

/- Computer exercise sheet 3 -/


-- Exercise 1

-- Replace each 'sorry' with a proof term.

section

variable (A B C : Prop)

example : A → A :=
  sorry

example : A → B → A :=
  sorry

example : (A → B → C) → (A → B) → A → C :=
  sorry

example : ¬ A → A → B :=
  sorry

#check False.rec

example : (A → ¬ A) → ¬ A :=
  sorry

end


-- Exercise 2

-- Replace each 'sorry' with a term of the corresponding type.

section

variable (B : Unit ⊕ Unit → Type)

#check Unit

#check (() : Unit)
#check Sum.inl
#check Sigma.rec
#check Sum.rec
#check Prod.rec

example : (Σ (a : Unit ⊕ Unit), B a) → (B (Sum.inl ())) ⊕ (B (Sum.inr ())) :=
  sorry

example : (B (Sum.inl ())) ⊕ (B (Sum.inr ())) → Σ (a : Unit ⊕ Unit), B a :=
  sorry

example : ((a : Unit ⊕ Unit) → B a) → (B (Sum.inl ())) × (B (Sum.inr ())) :=
  sorry

example : (B (Sum.inl ())) × (B (Sum.inr ())) → (a : Unit ⊕ Unit) → B a :=
  sorry

end


-- Exercise 3

-- Give two examples of pointed type, magmas and pointed magmas each.

section

def PointedType : Type 1 := Σ (A : Type), A

def Magma : Type 1 := Σ (A : Type), A → A → A

def PointedMagma : Type 1 := Σ (A : Type), A × (A → A → A)

end


-- Exercise 4

-- Define functions between the types of types, magmas, pointed types and pointed magmas using 'def'.

section



end

end Sheet1.Part03


-- ----------------------------------------------------------------------------
-- Part 4: 04_InductiveTypesAndRecursion
-- ----------------------------------------------------------------------------

namespace Sheet1.Part04

/- Computer exercise sheet 4 -/


-- Exercise 1

-- Consider the inductive type of natural numbers given as follows.

namespace Hidden

inductive MyNat
  | zero : MyNat
  | succ : MyNat → MyNat

#check MyNat.rec

-- Check the type of MyNat, MyNat.zero, MyNat.succ and MyNat.rec.



-- Define addition of natural numbers. You may use 'match ... with'.

def add : MyNat → MyNat → MyNat := by
  sorry

example : MyNat → MyNat → MyNat :=
  sorry

-- Define 'two' to represent the number 2 in MyNat and use '#eval' to compute 2 + 2.

def two : MyNat := sorry


end Hidden


-- Exercise 2

-- Define an inductive type 'Two' using 'inductive' by specifying constructors as for MyNat in Exercise 1.
inductive Two
  | zero : Two
  | one : Two
  deriving Repr

section



-- Check the type of Two.rec.



-- Define functions from Two to Unit ⊕ Unit and from Unit ⊕ Unit to Two.

def f : Two → Unit ⊕ Unit :=
  sorry

def g : Unit ⊕ Unit → Two :=
  sorry

-- Evaluate the corresponding compositions on Sum.inl (), Sum.inr () and Two.zero, Two.one.



end


-- Exercise 3

section

-- Check the type of 0 and Nat.succ.



-- Define the less or equal relation on natural numbers.



-- Show if the successors of two natural numbers are less or equal, then so are they.



-- Show that the relation Leq is reflexive and transitive.



end


-- Exercise 4

namespace Hidden

-- Define a type List of lists of natural numbers as an inductive type via constructors. Note that there is an empty list and for every list of natural numbers one can always append another natural number.



-- Define a function that reverses the order of the entries of a list. It may be helpful to define an auxilary function conc that concatinates two lists.





end Hidden

end Sheet1.Part04


-- ----------------------------------------------------------------------------
-- Part 5: 05_EqualityAndInduction
-- ----------------------------------------------------------------------------

namespace Sheet1.Part05

/- Computer exercise sheet 5 -/


-- Exercise 1

section

-- Check the type of rfl, Eq.symm, Eq.trans, congrArg, and replace each 'sorry' by a term of the given type.



variable (A B : Type)
variable (x y z w : A)

example : x = y → y = x :=
  sorry

example : x = y → y = z → x = z :=
  sorry

example : x = y → x = z → y = z :=
  sorry

variable (f : A → B)

example : x = y → f x = f y :=
  sorry

example : x = y → x = z → f y = f z :=
  sorry

end


-- Exercise 2

-- Consider the inductive type of natural numbers given as follows.

namespace Hidden

inductive MyNat
  | zero : MyNat
  | succ : MyNat → MyNat

-- Give proof terms for the theorems myAddZero, myAddSucc and myAddComm.

def add : MyNat → MyNat → MyNat :=
  λ m =>
  match m with
  | MyNat.zero => λ n => n
  | MyNat.succ m' => λ n => MyNat.succ (add m' n)

theorem myAddZero : ∀ (m : MyNat), add m MyNat.zero = m :=
  sorry

theorem myAddSucc : ∀ (m n : MyNat), add m (MyNat.succ n) = MyNat.succ (add m n) :=
  sorry

theorem myAddComm : ∀ (m n : MyNat), add m n = add n m :=
  sorry

end Hidden


-- Exercise 3

-- Show that the successors of equal natural numbers are equal

section



-- Consider the function pred and show that ∀ (n : Nat), pred (Nat.succ n) = n.

def pred : Nat → Nat :=
  λ n =>
  match n with
  | Nat.zero => 0
  | Nat.succ n' => n'



-- Show for every natural number n that if n is a successor, then Nat.succ (pred n) = n.



end


-- Exercise 4

section

-- Define an inductive type, determine the type of the induction operator on paper and check your result in Lean.



end

end Sheet1.Part05


-- ----------------------------------------------------------------------------
-- Part 6: 06_AlgebraicStructuresAndOrderRelations
-- ----------------------------------------------------------------------------

namespace Sheet1.Part06

/- Computer exercise sheet 6 -/


-- Exercise 1

section

#check rfl
#check Eq.symm
#check Eq.trans
#check congrArg
#check congrFun
#check congr

-- Check the types of 'Nat.add_assoc' and 'Nat.add_comm'.



-- Define a predicate 'isEven' that expresses whether a given natural number is even.



-- Show that sums of even numbers are even.



end


-- Exercise 2

namespace Hidden

-- Check the types of 'Sigma' and 'Exists'.



-- Define a type 'Group' of groups.



-- Give an example of a group.



end Hidden


-- Exercise 3

section

-- Define a type 'PartiallyOrderedType' of partially ordered types.



-- Give an example of a partially ordered type for a given underlying type P.

variable (P : Type)



end


-- Exercise 4

section

-- Check the type of 'Eq.propIntro', 'Eq.mp' and 'Eq.mpr'.



-- Show propositions are equivalent iff they are equal.



end

end Sheet1.Part06
