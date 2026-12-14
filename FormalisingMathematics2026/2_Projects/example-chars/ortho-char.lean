import Mathlib.RepresentationTheory.Character
import Mathlib.Basic.Complex.Basic

/-! copyright -/

variable {G V W : Type*} [Group G] [Finite G]
variable [AddCommGroup V] [Module ℂ V]
variable [AddCommGroup W] [Module ℂ W]
variable (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

-- #check ℂ
