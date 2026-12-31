module

public import PCoeff.MoorTwo
public import PCoeff.MoorPaid

/-! # Using the total exterior sum against a large scale -/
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


theorem Billed.extra (h : Billed p w G X (depth R Q) {i,j} b)
    (hR : 0 < R) (hi : Q i = 1) (hj : Q j = 1)
    (hh : restricts p w G (gather (outer i j)) R) (m : Fin k) :
    Paid p w G X (depth R Q) (b*(1/Q m)) := by
  by_cases hm : Q m = 1
  · simpa only [hm,div_one,mul_one] using h.finish
  have hm₁ : m ≠ i := by rintro rfl; contradiction
  have hm₂ : m ≠ j := by rintro rfl; contradiction
  exact (h.take (by simp [hm₁,hm₂]) (ready_sum hh hm₁ hm₂) hR zero_lt_one).finish

theorem pair_outer (i j : Fin k) : outer i j = outer j i := by
  ext m; simp [outer,and_comm]

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
