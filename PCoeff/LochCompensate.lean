module

public import PCoeff.LochPrice

/-! # Three disjoint replacements with compensating scales -/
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

namespace Price
variable (h : Price p w G X Q R b K u)
include h


theorem compensate (hj : Q j = 1) (ha : 0 < a)
    (h₁ : Ready p w G j ∅ (R*a))
    (h₂ : Looks p w G R F u) (hi : i ∈ F) (hh : j ∉ F)
    (hz : Looks p w G R Z (Q i)) (hm : m ∈ Z) (hm' : 1 ≤ Q m)
    (hj' : j ∉ Z) (hi' : i ∉ Z) : 1 ≤ K*a := by
  have hb := h.start.take (by simp) h₁ h.rate ha
  simp only [hj,div_one,Finset.insert_empty] at hb
  have hp := use_sum hb h.rate h.small h₂ hi (by simpa using hh)
  have hf := use_sum hp h.rate (h.pos i) hz hm (by simp [hj',hi'])
  have he : b*a*(u/Q i)*(Q i/Q m) = b * (u*a/Q m) := by
    have hi₀ := (h.pos i).ne'
    have := (h.pos m).ne'
    field_simp
  rw [he] at hf
  have ht := h.high hf.finish
  rw [← mul_div_assoc,lt_div_iff₀ (h.pos m),mul_left_comm] at ht
  exact hm'.trans (lt_of_mul_lt_mul_left ht h.small.le).le
end Price

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
