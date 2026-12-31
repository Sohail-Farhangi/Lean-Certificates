module

public import PCoeff.ShoalRows
public import PCoeff.ShoalReverse
public import PCoeff.PointFront
public import PCoeff.CoveRead

/-! # Consecutive low posts on a row -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Shoal
variable {W : List (Fin k)} {c₀ : ℝ}

open Prism.Hinge.Strand.Basin.Moor.Loch.Point Cove
namespace Gully
variable {S Z : Finset (Fin k)} {τ : ℝ} {D₁ D₂ : List (Fin k)}


structure Dip (W : List (Fin k)) (S : Finset (Fin k)) (z : Fin k → ℝ) (A b c τ : ℝ) : Prop where
  present : ∃ n ∈ W, n ∈ S
  high : ∀ U V, W = U++V → τ ≤ A + spanLen U z
  low : ∀ U n V, W = U++n::V → n ∈ S → A + spanLen U z ≤ c
  apart : ∀ U D V, W = U++D++V → (∃ n ∈ D, n ∉ S) → b < |spanLen D z|
  small : c ≤ b
  pos : 0 ≤ τ

theorem leading (S : Finset (Fin k)) (W : List (Fin k)) :
    ∃ U V, W = U++V ∧ (∀ n ∈ U, n ∈ S) ∧ (∀ n D, V = n::D → n ∉ S) := by
  by_cases h : ∃ n ∈ W, n ∉ S
  · obtain ⟨U,m,V,rfl,hm,hu⟩ := earliest (fun n ↦ n ∉ S) h
    refine ⟨U,m::V,rfl,fun n hn ↦ not_not.mp (hu n hn),?_⟩
    rintro n D he
    rwa [← (List.cons.inj he).1]
  exact ⟨W,[],by simp,fun n hn ↦ Classical.byContradiction fun h' ↦ h ⟨n,hn,h'⟩,by simp⟩

end Gully

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
