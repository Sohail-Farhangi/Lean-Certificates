module

public import PCoeff.StrandTip

/-! # Pieces beyond the winner on the bottom row are covered -/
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


theorem End.late (h : End p w B C) (hx : ∀ m, 0 < x m) (hj : j ∈ C)
    (hl : spanLen C x ≤ x w) : piece p.bottom x j ⊆ cell p w x := by
  have hu := h.valid.2.1
  have hd := h.jump x
  unfold Rows.jump at hd
  have ha : position p.bottom x w + x w ≤ position p.bottom x j := by
    rw [h.bottom] at hu ⊢
    have hn := List.nodup_cons.mp (List.nodup_append.mp hu).2.1
    have he : j ≠ w := fun h ↦ hn.1 (h ▸ hj)
    have hb : j ∉ B := fun h' ↦ hu.disjoint h' (List.mem_cons_of_mem _ hj)
    rw [suffix_position hu,position_out _ _ hb,position,ite_eq_right he]
    exact le_add_of_nonneg_right (position_nonneg _ _ hx) |>.trans_eq (add_assoc ..)
  intro t ht
  have ht' := (piece_subset_base h.valid.2.1 (fun m ↦ (h.valid.2.2 m).2) hx j ht).2
  exact ⟨le_trans (by linarith only [ha,hd,hl]) ht.1,ht'.trans_eq (h.end_top x).symm⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
