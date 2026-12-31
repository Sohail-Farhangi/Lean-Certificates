module

public import PCoeff.LochPrice

/-! # One reserved coordinate with a short linear form -/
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


theorem single (he : Looks p w G R F u) (hi : i ∈ F) (hh : 1 ≤ Q i) :
    Anchor p w G X Q R b u {i} := by
  refine ⟨?_,?_⟩
  · exact reduce_sum (by simpa using h.start : Billed p w G X (depth R Q) ∅ (b*1))
      h.cost h.rate h.small he hi (by simp) (h.pos i) hh
  intro Z a ha hz hZ
  exact h.one ha hz (by simpa using hZ : i ∈ Z) hh

theorem double (hj : Q j = 1) (ha : 0 < a) (ht : a ≤ Q i)
    (h₁ : Ready p w G j ∅ (R*a))
    (h₂ : Looks p w G R F u) (hi : i ∈ F) (hh : j ∉ F) :
    Anchor p w G X Q R b u {i,j} := by
  have hz := h.start.take (by simp) h₁ h.rate ha
  simp only [hj,div_one,Finset.insert_empty] at hz
  refine ⟨reduce_sum hz h.cost h.rate h.small h₂ hi (by simpa using hh) (h.pos i) ht,?_⟩
  intro Z c hc he hZ
  by_cases hm : j ∈ Z
  · exact h.one hc he hm hj.ge
  have hm' : i ∈ Z := by simpa [hm] using hZ
  exact (reduce_sum hz h.cost h.rate hc he hm' (by simpa using hm) (h.pos i) ht).finish
end Price

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
