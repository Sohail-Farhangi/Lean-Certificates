module

public import PCoeff.GlenSwitchBand
public import PCoeff.TraverseCross
public import PCoeff.RowPreserves

/-! # Switching from one entire return word into the next -/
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


namespace Glen
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}


variable {r₁ : Rows (Fin k)} {M₃ : List (Arrow (Fin k))}

theorem transition (hp : p.Valid) (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀)
    (h' : Walk r₀ M₃ r₁) (hw' : Widths M₃ a₀ b₀)
    (hi : l ∉ itinerary M₀ i) (hl : l ∈ itinerary (M₀++M₃) n)
    (hj : i ∈ itinerary M₃ j) :
    ∃ G, volume.real (Traverse.cross r₁ b₀ n j) = volume.real G ∧ Band p x l r₀ a₀ i G := by
  rw [itinerary_append] at hl
  have hs : Switch M₀ l i (itinerary M₃ n ++ itinerary M₃ j) :=
    ⟨_,_,rfl,hl,hj⟩
  refine switch_band hp h hw (h.width_iff.mp hw).1 hi hs
    (measurableSet_Ico.inter (measurableSet_Ico.preimage (Order.measurable_iet r₁ b₀))) ?_
  intro a ha
  exact ⟨_,Edge.follow_add (read_letter h' (h.valid hp) hw' ha.1)
    (read_letter h' (h.valid hp) hw' ha.2)⟩

end Glen
end Riding
end Defect
end PMix.Fixed
