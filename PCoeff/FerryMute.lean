module

public import PCoeff.FerryFlat
public import PCoeff.FerryLocate

/-! # A label absent from the return word is insensitive to the corresponding width -/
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


theorem mute (h : Walk p J r₀) (hp : p.Valid) (hw : Widths J x a₀)
    (he : itinerary J i = B++l::C) (hl : l ∉ itinerary J j) :
    Mute a₀ j (a₀ ⬝ᵥ anchor p r₀ J l i B) := by
  refine ⟨_,lattice p r₀ J l i B,flat (x:=a₀) (b:=x l) ?_,rfl⟩
  intro a ha
  have hv (m : Fin k) : 0 < (a₀ + Pi.single j a : Fin k → ℝ) m := by
    have hm := (h.width_iff.mp hw).1 m
    rw [Pi.add_apply,Pi.single_apply]
    split <;> positivity
  have hw' := h.width_iff.mpr ⟨hv,rfl⟩
  have hh := (locate h hp hw' he (v:=0) ⟨le_rfl,hv i⟩).2
  rwa [zero_add,same h hw hl] at hh

end Ferry
end Riding
end Defect
end PMix.Fixed
