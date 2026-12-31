module

public import PCoeff.StrandTip
public import PCoeff.StrandShare

/-! # The exact contributions to terminal loss -/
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


def burden (p : Rows (Fin k)) (w : Fin k) (x z : Fin k → ℝ) (j : Fin k) :=
  Suspend.up p z j * share (cell p w x)ᶜ (piece p.top x j) +
    dn p z j * share (cell p w x)ᶜ (piece p.bottom x j)

theorem burden_pos (hz : z ∈ cone p) (x : Fin k → ℝ) (w j : Fin k) :
    0 ≤ burden p w x z j :=
  add_nonneg (mul_nonneg (hz.1 _) measureReal_nonneg) (mul_nonneg (hz.2 _) measureReal_nonneg)

theorem burden_sum (hx : ∀ i, 0 < x i) (p : Rows (Fin k)) (w : Fin k) (z : Fin k → ℝ) :
    ∑ j, burden p w x z j = Suspend.height p z ⬝ᵥ x - weight p x z (cell p w x) := by
  rw [eq_sub_iff_add_eq',← weight_compl (G:=cell p w x) measurableSet_Ico p hx z]
  unfold burden
  rw [Finset.sum_add_distrib]
  rfl

theorem End.before (h : End p w B C) (hx : ∀ m, 0 < x m) (hj : j ∈ B)
    (hd : 0 ≤ spanLen C x) (z : Fin k → ℝ) :
    burden p w x z j = Suspend.height p z j * x j := by
  have hn := h.valid.2.1
  rw [h.bottom] at hn
  have he : j ≠ w := fun e ↦ hn.disjoint hj (by rw [e]; exact List.mem_cons_self)
  have hu := h.jump x
  unfold Rows.jump at hu
  rw [burden,full_loss _ hx (h.top_tip hx he),
    full_loss _ hx ((h.bot_tip hx hj).trans (by linarith)),height_eq,add_mul]

end Strand

end Hinge

end Prism
end PMix.Fixed
