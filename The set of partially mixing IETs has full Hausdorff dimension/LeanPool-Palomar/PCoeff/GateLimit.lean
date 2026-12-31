module

public import PCoeff.GateSite

/-! # Transfer of the primitive limit to either orientation -/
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

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

namespace Site
variable (h : Site p)


def zone (u : ℝ) := reorient h.side ⁻¹' Axis.key (face h.side h.chart.val) h.w h.after u

theorem zone_event (u : ℝ) : Dock.Event (h.zone u) :=
  event_oriented _ (Axis.key_event h.layout u)

theorem available (hs : Standard p) :
    (interior (cone (face h.side h.chart.val))).Nonempty := by
  obtain ⟨l,hl⟩ := h.chart.property
  obtain ⟨z,hz⟩ := hs.interior_point
  exact ⟨_,face_inside _ (undo_inside hl hs.1 hz)⟩

theorem solitary (hf : Solitary p) : Solitary (face h.side h.chart.val) := by
  have hu := hf.forward h.chart.property
  cases h.side
  · exact hu
  exact Mirror.solitary hu

theorem limit (hk : 3 ≤ k) (hs : Standard p) (hf : Solitary p) :
    Axis.Limit (Axis.strip h.chart.val h.w h.zone) := by
  have ht := Axis.key_limit hk (h.solitary hf) (h.available hs) h.layout
  constructor
  · intro u hu
    rw [Axis.strip,zone,rotated_region _ _ _ (Axis.key_event h.layout u)]
    exact ht.finite u hu
  obtain ⟨c,hc⟩ := ht.tends
  refine ⟨c,?_⟩
  simp only [Measure.real,Axis.strip,zone,rotated_region _ _ _ (Axis.key_event h.layout _)]
  exact hc

end Site

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
