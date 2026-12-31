module

public import PCoeff.MoorHorizontal
public import PCoeff.MoorVertical

/-! # Fitting the unbounded-height profile -/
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

namespace Tight
variable (h : Tight p i j A R u x z)
include h


theorem fits :
    (cutscreen p h.different).Profile p A R u (factorAt p i j x z) x z := by
  refine ⟨h.positive,h.width i,h.area,?_,?_,h.horizontal,h.vertical,?_,?_,h.total,?_⟩
  · change factorAt p i j x z i = 1
    simp [factorAt,outer]
  · change factorAt p i j x z j = 1
    simp [factorAt,outer]
  · intro m
    simp only [cutscreen]
    split
    next hm => exact h.lift hm.1 (prefix_le h.cone m).2
    next hm => exact h.outside hm h.one
  · intro m
    simp only [cutscreen]
    split
    next hm => exact h.lift hm.1 (prefix_le h.cone m).1
    next hm => exact h.outside hm h.two
  rw [read_apply]
  exact h.word

omit h in
theorem capture (d : Port p E J q) (hraw : x ∈ raw (marked E J d.gap.val))
    (hw : Widths d.start x y) (hA : A ≠ []) (hl : A.length ≤ 2*k)
    (hh : Tight q i j A R u y (undo d.start z)) :
    (x,z) ∈ census (scheme p) E J R u :=
  census_capture (scheme p) d hraw hw ⟨(i,j),hh.different⟩ hA hl hh.fits

end Tight

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
