module

public import PCoeff.StrandEnd

/-! # The part of each piece outside a terminal interval -/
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


theorem End.top_tip (h : End p w B C) (hx : ∀ m, 0 < x m) (hj : j ≠ w) :
    tip p.top x j ≤ position p.top x w := by
  obtain ⟨A,ha⟩ := h.top
  have hu := h.valid.1
  have ht := (h.valid.2.2 j).1
  rw [ha] at hu ht ⊢
  rw [suffix_position hu]
  exact prefix_tip hx ((List.mem_append.mp ht).resolve_right (by simp [hj]))

theorem End.bot_tip (h : End p w B C) (hx : ∀ m, 0 < x m) (hj : j ∈ B) :
    tip p.bottom x j ≤ position p.bottom x w := by
  have hu := h.valid.2.1
  rw [h.bottom] at hu ⊢
  rw [suffix_position hu]
  exact prefix_tip hx hj

theorem full_loss (L : List (Fin k)) (hx : ∀ m, 0 < x m)
    (ht : tip L x j ≤ position p.top x w) :
    share (cell p w x)ᶜ (piece L x j) = x j := by
  have hh : cell p w x ∩ piece L x j = ∅ :=
    eq_empty_of_forall_notMem fun _ h ↦ h.2.2.not_ge (ht.trans h.1.1)
  have h := share_compl (G:=cell p w x) measurableSet_Ico L hx j
  rwa [show share (cell p w x) (piece L x j) = 0 by rw [share,hh,measureReal_empty],
    zero_add] at h

end Strand

end Hinge

end Prism
end PMix.Fixed
