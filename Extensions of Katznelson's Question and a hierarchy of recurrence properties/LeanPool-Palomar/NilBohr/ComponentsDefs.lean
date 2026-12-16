module

public import NilBohr.NilCoordinates

/-!
# Polynomial orbit returns on connected nilmanifolds

The difference convention uses a right inverse, so the first difference
of the word aⁿb⁻ⁿ is the conjugate of ab⁻¹ by aⁿ.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Arithmetic Filter
open scoped Topology

def diff {G : Type} [Group G] (f : ℕ → G) : ℕ → G := fun n => f (n+1) * (f n)⁻¹

def PolynomialOrbit {G : Type} [Group G] (f : ℕ → G) : Prop :=
  ∃ k : ℕ, ∀ n, diff^[k] f n = 1

/-- Arithmetic convergence for polynomial orbits in the connected case,
at the identity coset. -/
def ConnectedInput : Prop :=
  ∀ (M : Nilrotation) [ConnectedSpace M.G] (f : ℕ → M.G),
    f 0 = 1 → PolynomialOrbit f →
      Tendsto (fun n => ((f n : M.G) : M.G ⧸ M.Γ))
        arithmeticFilter (𝓝 ((1 : M.G) : M.G ⧸ M.Γ))

end NilBohr.NilSystems.Components
