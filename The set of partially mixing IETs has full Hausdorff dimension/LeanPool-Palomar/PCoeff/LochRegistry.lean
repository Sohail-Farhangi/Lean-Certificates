module

public import PCoeff.LochCell
public import PCoeff.MoorCensus

/-! # Two-scale cover of all marked intermediate sections -/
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

variable {N : ℕ} {L : Tags k N}

variable {r₀ : Record k}


abbrev Registry (p : Rows (Fin k)) := Charts p × Letters k × Record k

def whole (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (R u : ℝ) :=
  ⋃ I : Registry p, ⋃ N, ⋃ L : Tags k N,
    reached p I.1.val E J (cell I.1.val I.2.1.val.1 I.2.1.val.2 R u I.2.2 L)

theorem capture (d : Port p E J q) (h : x ∈ raw (marked E J d.gap.val))
    (hw : Widths d.start x y) (hu : 0 < u) (hi : i ≠ j)
    (hv : Window q i j y (undo d.start z) Q R u) :
    (x,z) ∈ whole p E J R u := by
  let r₀ := snapshot q i y (undo d.start z) Q R u
  let B : Registry p := (⟨q,d.start,d.left⟩,⟨(i,j),hi⟩,r₀)
  obtain ⟨N,L,hL⟩ := graded_exists i (scaled_pos hu hv.pos r₀.1)
  refine mem_iUnion.mpr ⟨B,mem_iUnion.mpr ⟨N,mem_iUnion.mpr ⟨L,mem_iUnion.mpr ⟨d,h,?_⟩⟩⟩⟩
  have he : undo d.start x = y := by rw [(d.left.width_iff.mp hw).2,cancel' d.left]
  rw [Dock.shift,he]
  exact ⟨Q,hv,rfl,hL⟩

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
