module

public import PCoeff.GlenTransition
public import PCoeff.TraverseWide

/-! # Full overlap at the right endpoints -/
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


theorem terminal (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : Terminal p.bottom i) (hj : Terminal p.top j) :
    volume.real (Traverse.cross p x i j) = min (x i) (x j) := by
  rw [Traverse.cross_volume hp hx]
  have h₁ := hi.total hp.2.1 (fun m ↦ (hp.2.2 m).2) x
  have h₂ := hj.total hp.1 (fun m ↦ (hp.2.2 m).1) x
  rcases le_total (x i) (x j) with h|h
  · have hs : piece p.bottom x i ⊆ piece p.top x j := by
      intro u hu
      exact ⟨by linarith only [hu.1,h₁,h₂,h],by linarith only [hu.2,h₁,h₂]⟩
    rw [inter_eq_self_of_subset_left hs,min_eq_left h]
    exact Traverse.part_length _ hx _
  have hs : piece p.top x j ⊆ piece p.bottom x i := by
    intro u hu
    exact ⟨by linarith only [hu.1,h₁,h₂,h],by linarith only [hu.2,h₁,h₂]⟩
  rw [inter_eq_self_of_subset_right hs,min_eq_right h]
  exact Traverse.part_length _ hx _

end Glen
end Riding
end Defect
end PMix.Fixed
