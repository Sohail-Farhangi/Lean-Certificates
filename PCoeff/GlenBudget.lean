module

public import PCoeff.GlenBound
public import PCoeff.GlenRoll
public import PCoeff.GlenTransfer
public import PCoeff.BarrierShrink

/-! # Uniform bound for all accessible fresh entries at a later cut -/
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

omit [MeasurableEq X]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}


theorem budget [StandardBorelSpace X] (Z : Floor W p x z d P)
    (hc : Calibrated Z hm K) (hd : 0 < d) (hK : 0 ≤ K)
    (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀) (hi : l ∉ itinerary M₀ i)
    (he : 0 ≤ e) (ht : Toll p x z P l e G A)
    (hg : 0 < |r₀.jump a₀ i|) (hb : 8*|r₀.jump a₀ i| ≤ a₀ i) (he' : 8*e ≤ a₀ i)
    (hF : MeasurableSet F) (hs : F ⊆ Fresh (a₀ i) (r₀.jump a₀ i))
    (ha : ∀ v ∈ F, Access p x l G (L r₀ a₀ i+v)) :
    a₀ i * height r₀ (undo M₀ z) i * volume.real F ≤ 8*K*μ.real A*|r₀.jump a₀ i| := by
  have Z' : Floor W p x (product ℝ M₀ *ᵥ undo M₀ z) d P := by rw [cancel h]; exact Z
  have hc' : Calibrated Z' hm K := by
    revert Z'
    rw [cancel h]
    intro Z'
    exact hc
  obtain ⟨c,_,Z₀,hc₁⟩ := Barrier.shrink Z' hc' h hw hd i
  refine bound Z₀ hc₁ hK hg hb he he' hF hs ?_
  intro v hv n hn y hy
  exact transfer Z h hw hi he ht hn
    ((ha v hv).roll Z.valid h hw Z₀.widths hi (hs hv).1 (hn.mem he)) hy

end Glen
end Riding
end Defect
end PMix.Fixed
