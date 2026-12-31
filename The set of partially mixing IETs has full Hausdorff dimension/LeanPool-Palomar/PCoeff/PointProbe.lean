module

public import PCoeff.PointPattern

/-! # Detecting the opposite terminal from an interior prefix -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

namespace Loch
variable {I F Z H₀ : Finset (Fin k)} {b₀ B₀ : ℝ}

namespace Point
variable {B₁ B₂ : List (Fin k)}

namespace Pattern
variable (h : Pattern p i j x z Q R u F I)
include h


theorem probe (hr : Readout p i x z Q R u G K)
    (hm : m ∈ I \ F) : Ready p i G j ∅ (K*Q m) := by
  obtain ⟨hI,hF⟩ := Finset.mem_sdiff.mp hm
  have hj : m ≠ j := (Finset.mem_erase.mp (h.exterior hI)).1
  have he : ∃ S, (Prior p.top m S ∨ Prior p.bottom m S) ∧ j ∈ S := by
    rcases h.row with hh|hh
    · obtain ⟨S,hs,ht⟩ := hh.later (h.valid.2.2 m).1 hF hj
      exact ⟨S,.inl hs,ht⟩
    obtain ⟨S,hs,ht⟩ := hh.later (h.valid.2.2 m).2 hF hj
    exact ⟨S,.inr hs,ht⟩
  obtain ⟨S,hs,ht⟩ := he
  have hh := hr.localize m S ((mul_le_mul_of_nonneg_right
    (flag h.valid h.cone hs) h.pivot.le).trans (h.cover m hI))
  exact hh.ready ht (by simp)

end Pattern
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
