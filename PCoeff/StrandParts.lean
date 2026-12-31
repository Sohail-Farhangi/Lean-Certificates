module

public import PCoeff.StrandLate
public import PCoeff.StrandBurden

/-! # Contributions from the suffix and its endpoint -/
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


theorem no_loss (h : F ⊆ G) : share Gᶜ F = 0 := by
  rw [share,show Gᶜ ∩ F = ∅ from eq_empty_of_forall_notMem fun _ hh ↦ hh.1 (h hh.2),
    measureReal_empty]

theorem End.after (h : End p w B C) (hx : ∀ m, 0 < x m) (hj : j ∈ C)
    (hl : spanLen C x ≤ x w) (z : Fin k → ℝ) :
    burden p w x z j = Suspend.up p z j * x j := by
  have hn := h.valid.2.1
  rw [h.bottom] at hn
  have he : j ≠ w := fun e ↦ (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1 (e ▸ hj)
  rw [burden,full_loss _ hx (h.top_tip hx he),no_loss (h.late hx hj hl),mul_zero,add_zero]

theorem End.winner (h : End p w B C) (hx : ∀ m, 0 < x m)
    (hl : spanLen C x ≤ x w) (z : Fin k → ℝ) :
    burden p w x z w = dn p z w * spanLen C x := by
  rw [burden,no_loss (show piece p.top x w ⊆ cell p w x from Set.Subset.refl _),mul_zero,zero_add,
    loss_jump (h.jump x) (spanLen_nonneg C hx) hl]

end Strand

end Hinge

end Prism
end PMix.Fixed
