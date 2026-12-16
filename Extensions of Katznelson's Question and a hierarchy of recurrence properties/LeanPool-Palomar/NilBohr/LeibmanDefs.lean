module

public import NilBohr.MalcevPowers

/-! # Polynomial maps into a group, defined by successive discrete derivatives -/

@[expose] public section
namespace NilBohr.Malcev

variable {A G : Type} [AddCommMonoid A] [Group G]

def D (u : A) (f : A → G) : A → G := fun x => f (x+u) * (f x)⁻¹

def Vanish : ℕ → (A → G) → Prop
  | 0, f => ∀ x, f x = 1
  | n+1, f => ∀ u : A, Vanish n (D u f)

def Poly (f : A → G) : Prop := ∃ k, Vanish k f

end NilBohr.Malcev
