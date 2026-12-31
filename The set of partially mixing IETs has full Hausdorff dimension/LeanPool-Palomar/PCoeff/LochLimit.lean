module

public import PCoeff.LochPrice

/-! # A short sum bounds each of its letters -/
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


theorem limit (he : Looks p w G R F u) (hi : i ∈ F) :
    Q i < K := by
  have ht := h.high (use_sum h.start h.rate h.small he hi (by simp)).finish
  rw [← mul_div_assoc,lt_div_iff₀ (h.pos i),mul_comm K] at ht
  exact lt_of_mul_lt_mul_left ht h.small.le

theorem capped (hd : Billed p w G X (depth R Q) S (b*u))
    (he : Looks p w G R F 1) (hi : i ∈ F) (hs : Disjoint F S) :
    Q i < K := by
  simpa using h.bound hd zero_lt_one he hi hs

theorem ratio (hj : Q j = 1) (ha : 0 < a)
    (h₁ : Ready p w G j ∅ (R*a))
    (h₂ : Looks p w G R F u) (hi : i ∈ F) (hh : j ∉ F) :
    Q i < K*a := by
  have hz := h.start.take (by simp) h₁ h.rate ha
  simp only [hj,div_one,Finset.insert_empty] at hz
  have hp := use_sum hz h.rate h.small h₂ hi (by simpa using hh)
  rw [mul_assoc] at hp
  have ht := h.high hp.finish
  rw [← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ (h.pos i),
    ← mul_assoc,mul_comm (K*a)] at ht
  exact lt_of_mul_lt_mul_left ht h.small.le
end Price

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
