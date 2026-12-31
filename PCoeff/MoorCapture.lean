module

public import PCoeff.MoorCensus

/-! # Fitting an actual intermediate port to the cover -/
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

variable {N : ℕ} {L : Tags k N}


theorem census_capture (F : Scheme p) (d : Port p E J q) (h : x ∈ raw (marked E J d.gap.val))
    (hw : Widths d.start x y) (I : Letters k) (hU : U ≠ []) (hl : U.length ≤ 2*k)
    (hv : (F ⟨q,d.start,d.left⟩ I).Profile q U R u v y (undo d.start z)) :
    (x,z) ∈ census F E J R u := by
  cases U with
  | nil => contradiction
  | cons a U =>
    let B : Basin.Index p := (⟨q,d.start,d.left⟩,I,a,⟨U,by simp at hl; omega⟩)
    obtain ⟨N,L,hL⟩ := graded_exists a hv.pos
    refine mem_iUnion.mpr ⟨B,mem_iUnion.mpr ⟨N,mem_iUnion.mpr ⟨L,mem_iUnion.mpr ⟨d,h,?_⟩⟩⟩⟩
    have he : undo d.start x = y := by rw [(d.left.width_iff.mp hw).2,cancel' d.left]
    rw [Dock.shift,he]
    exact ⟨v,hL,hv⟩

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
