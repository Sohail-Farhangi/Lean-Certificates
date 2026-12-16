module

public import NilBohr.AlweissVertical
public import NilBohr.AlweissOrbit

/-! # Eigenvalues parametrized by integer rows -/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {N : ℕ}

def rowValue (a : Torus N) (w : Fin N → ℤ) : UnitAddCircle := ∑ i, w i • a i

def realRow (w : Fin N → ℤ) : Fin N → ℝ := fun i => (w i : ℝ)

def IsEigen (T : X ≃ₜ X) (u : UnitAddCircle) (f : X → UnitAddCircle) : Prop :=
  Continuous f ∧ ∀ z, f (T z) = f z + u

/-- A real vector space of rows capturing every eigenvalue at the fixed
list of frequencies. -/
def SpectrumBound (R : Z ≃ₜ Z) (a : Torus N) (D : ℕ) : Prop :=
  ∃ W : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ W ≤ D ∧
    ∀ w : Fin N → ℤ, ∀ f, IsEigen R (rowValue a w) f → realRow w ∈ W

end NilBohr.Alweiss
