module

public import PCoeff.GlenMargin
public import PCoeff.GlenPhase
public import PCoeff.GlenAccess
public import PCoeff.GlenPay
public import PCoeff.TraversePair

/-! # Transferred control at every height in an avoiding return column -/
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


theorem transfer (Z : Floor W p x z d P)
    (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀) (hi : l ∉ itinerary M₀ i)
    (he : 0 ≤ e) (ht : Toll p x z P l e G A) (hv : room (a₀ i) e v)
    (ha : Access p x l G (L r₀ a₀ i+v)) (hy : y ∈ Ico 0 (height r₀ (undo M₀ z) i)) :
    P (L r₀ a₀ i+v) y ∈ A := by
  rw [← Traverse.cost_label h Z.valid z i] at hy
  obtain ⟨B,j,C,hc,hb⟩ := phase _ hy
  obtain ⟨u,hu,hu'⟩ := margin Z.valid Z.widths h hw hc he hv
  rw [hc] at hi
  have hB : l ∉ B := fun h' ↦ hi (List.mem_append.mpr (Or.inl h'))
  have hj : j ≠ l := by
    rintro rfl
    exact hi (List.mem_append.mpr (Or.inr List.mem_cons_self))
  obtain ⟨a,ha',U,hU,hf⟩ := ha.extend hu hB
  have hp := ht _ _ _ _ hf hU hj hu' ha' _ hb
  rwa [← Riding.climb Z hu,add_sub_cancel] at hp

end Glen
end Riding
end Defect
end PMix.Fixed
