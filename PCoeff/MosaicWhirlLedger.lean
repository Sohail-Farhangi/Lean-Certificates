module

public import PCoeff.MosaicWhirlMass
public import PCoeff.MosaicAdjust

/-! # Conservation of the balance under top rotations -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

namespace Whirl
variable (h : Whirl p q w l)
include h


theorem fix_term (hx : Prepared q w x v d L) (hi : i ∈ L) :
    correction p w (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d i =
      correction q w x v d i := by
  have hw : Widths l (product ℝ l *ᵥ x) x := h.walk.width_iff.mpr ⟨hx.pos,rfl⟩
  have he : tip p.top (product ℝ l *ᵥ x) i = tip q.top x i := by
    rw [tip,h.front,h.other (skip hx hi),tip]
  rw [correction,correction,h.missed hx hi,h.gate_mass hx.pos hx.short,he,
    common_mass h.walk h.left.ok hw
      (tip_le h.right.ok.1 (fun j ↦ (h.right.ok.2.2 j).1) hx.pos i)]

theorem preserve (hx : Prepared q w x v d L) (z : Fin k → ℝ) :
    ledger p w (product ℝ l *ᵥ x) (product ℝ l *ᵥ z) (product ℝ l *ᵥ v) d L =
      ledger q w x z v d L := by
  have hw : Widths l (product ℝ l *ᵥ x) x := h.walk.width_iff.mpr ⟨hx.pos,rfl⟩
  have hd : |-d| ≤ x w := by rw [abs_neg,abs_of_nonneg hx.nonneg]; exact hx.short
  rw [adjust h.left.ok hw.positive,adjust h.right.ok hx.pos,Matrix.dotProduct_mulVec,
    ← height_walk h.walk h.left.ok,single_winner h.walk h.left.ok hw h.winner hd]
  congr 1
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hi' := List.mem_toFinset.mp hi
  rw [h.fix_term hx hi',h.other (skip hx hi')]

end Whirl

end Mosaic

end PMix.Fixed
