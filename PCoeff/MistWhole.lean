module

public import PCoeff.MistStill

/-! # Disjoint and contained early intervals at the terminal base -/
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


theorem head_void (ht : tip A x i ≤ position p.top x w) (d : ℝ) :
    headMass (cell p w x) A x i d = 0 := by
  have hh : cell p w x ∩ frontPart A x i d = ∅ :=
    eq_empty_of_forall_notMem fun _ h ↦ h.2.1.2.not_ge (ht.trans h.1.1)
  rw [headMass,share,hh,measureReal_empty]

theorem head_full (ht : piece A x i ⊆ G) (hx : 0 < x i) (hd : 0 ≤ d) :
    headMass G A x i d = min (x i) d := by
  rw [headMass_eq,share,inter_eq_self_of_subset_right]
  · rw [measureReal_def,Real.volume_Ico,add_sub_cancel_left,
      ENNReal.toReal_ofReal (le_min hx.le hd)]
  exact (Set.Ico_subset_Ico le_rfl (add_le_add_right (min_le_left _ _) _)).trans ht

end Strand

end Hinge

end Prism
end PMix.Fixed
