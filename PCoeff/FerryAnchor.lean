module

public import PCoeff.AltoContains
public import PMix.SignGap
public import PCoeff.RidingProfile

/-! # The coordinate row of a level in the enclosing column -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed









namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Ferry
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen


theorem along_grid (hf : Grid f) (J : List (Arrow (Fin k))) :
    Grid (f ᵥ* product ℝ J) := by
  have h (m : Fin k) : ∃ a : ℤ, (f ᵥ* product ℝ J) m = a := by
    have h₀ := hf.dot (vector_grid (itinerary J m))
    rw [Edge.transported,vector_one,mulVec_single_one] at h₀
    exact h₀
  choose a ha using h
  exact ⟨a,funext ha⟩

def anchor (p r : Rows (Fin k)) (J : List (Arrow (Fin k))) (l i : Fin k)
    (B : List (Fin k)) : Fin k → ℝ :=
  vector (prior i r.top) -
    (vector (prior l p.top) - height p (vector B)) ᵥ* product ℝ J

theorem lattice (p r : Rows (Fin k)) (J : List (Arrow (Fin k))) (l i : Fin k)
    (B : List (Fin k)) : Grid (anchor p r J l i B) :=
  (vector_grid _).sub (along_grid ((vector_grid _).sub (grid_height _ (vector_grid _))) _)

end Ferry
end Riding
end Defect
end PMix.Fixed
