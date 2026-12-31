module

public import PCoeff.RayPool

/-! # Measured concentration of all moderate visits inside the original test -/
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

namespace Anchor
variable (h : Anchor p)

open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))} {D : Port p E J h.chart.val}


theorem modest_sum (K : Return.Cut p E J) (hs : Standard p) (hk : 3 ≤ k)
    (hu : u ∈ Ioo (0:ℝ) 1) (hr : Solitary p)
    (he : ∀ x ∈ slice J, ∀ o, b ≤ x o)
    (hδ : 0 < δ) (h₁ : δ ≤ b) (h₂ : δ < b * (Speed.length E)⁻¹ ^ 2)
    (Q : ℝ) :
    (∑' h : Anchor p, pairedLaw p E J (h.pool E J δ Q u)) ≤
      pairedLaw p E J (observed (test p E J) u) := by
  rw [← measure_iUnion (pools_disjoint K hs hk hu δ Q) (fun h ↦ h.pool_meas K hs _ _ _)]
  refine measure_mono (Set.iUnion_subset fun h ↦ Set.iUnion_subset fun D ↦ ?_)
  rintro ⟨x,z⟩ hd
  exact h.detects D K hs hr he hδ h₁ h₂ hd.2.1.1 hd.2.1.2 hd.1

theorem modest_eq (K : Return.Cut p E J) (hs : Standard p)
    (D : Port p E J h.chart.val) (ht : roof 1 D.block ≤ Q * Hinge.size u) (δ : ℝ) :
    pairedLaw p E J (D.event (h.lower δ Q u)) =
      pairedLaw p E J (h.modest D δ Q u) := by
  apply measure_congr
  filter_upwards [law_support K hs] with a ha
  exact propext ⟨fun hh ↦ ⟨hh,ha,ht⟩,fun hh ↦ hh.1⟩

end Anchor

end Strand

end Hinge

end Prism
end PMix.Fixed
