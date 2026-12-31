module

public import PCoeff.GlenAdjacent
public import PCoeff.GlenRibbon

/-! # A switch in an itinerary yields a full-width band -/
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

theorem extract (hp : p.Valid) (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀)
    (hx : ∀ i, 0 < a₀ i) (h' : Walk r₀ M₃ r₁) (hw' : Widths M₃ a₀ b₀)
    (hi : l ∉ itinerary M₀ i) (hs : Switch M₀ l i (itinerary M₃ j)) :
    ∃ c, Band p x l r₀ a₀ i (Ico c (c+b₀ j)) := by
  obtain ⟨B,C,hU,hB,hC⟩ := hs
  obtain ⟨m,hm,hl⟩ := List.mem_flatMap.mp hB
  have hm' : m ≠ i := by rintro rfl; exact hi hl
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hm
  rw [List.append_assoc,List.cons_append] at hU
  have hv : l ∈ unfoldPath M₀ (U++[m]) :=
    List.mem_flatMap.mpr ⟨m,by simp,hl⟩
  obtain ⟨D,o,E,hE,ho,hD⟩ := adjacent hm' hv
    (show i ∈ V++C from List.mem_append.mpr (Or.inr hC))
  obtain ⟨c,h₁,h₂⟩ := ribbon (h.valid hp) hx h' hw' (hU.trans hE)
  exact ⟨c,landing hp h hw hx ho hD measurableSet_Ico h₁ h₂⟩

end Glen
end Riding
end Defect
end PMix.Fixed
