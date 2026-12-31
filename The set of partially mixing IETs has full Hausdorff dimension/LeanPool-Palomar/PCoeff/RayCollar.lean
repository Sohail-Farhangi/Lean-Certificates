module

public import PCoeff.RayAsymptotic

/-! # A fixed collar for the fan test in a given marked chart -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

open Anchor
variable {E J : List (Arrow (Fin k))} {ρ : ℝ}


theorem collar_choice (K : Return.Cut p E J) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧ δ < b * (Speed.length E)⁻¹ ^ 2 ∧
      Real.exp 1 * δ ≤ collar k * (Speed.length E)⁻¹ := by
  have hh := fee_pos K
  have he := collar_pos k
  let t := min b (min (b * (Speed.length E)⁻¹ ^ 2)
    ((collar k * (Speed.length E)⁻¹) / Real.exp 1))
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨δ,hδ,hd⟩ := exists_between ht
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₂
  exact ⟨δ,hδ,h₁.le,h₂,(le_div_iff₀' (Real.exp_pos _)).mp h₃.le⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
