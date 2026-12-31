module

public import PCoeff.MosaicLedger

/-! # An entire bottom tour trades one pending comparison for its actual cost -/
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

namespace Sweep
variable (h : Sweep p w i L l)
include h


theorem preserve (hx : Prepared p w x v d (i::L)) (z : Fin k → ℝ) :
    ledger p w (product ℝ l *ᵥ x) (product ℝ l *ᵥ z) (product ℝ l *ᵥ v) d L =
      ledger p w x z v d (i::L) := by
  have hi : i ∉ L := fun hi ↦ h.ne (List.mem_append_left _ hi) rfl
  rw [ledger,ledger,h.bill_increment hx.pos hx.nonneg hx.short,
    h.credit hx.pos (hx.small _ List.mem_cons_self) hx.short (hx.calm _ List.mem_cons_self),
    List.toFinset_cons,Finset.sum_insert (by simpa),add_assoc]
  congr 1
  congr 1
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  have hj' := List.mem_toFinset.mp hj
  have hji := h.ne (List.mem_append_left _ hj')
  rw [h.other hji]
  congr 1
  rw [fault,fault,h.other hji]
  apply share_congr
  intro a ha
  exact not_congr (h.turn_next hx.pos hx.short hj' ⟨(hx.pos j).le.trans ha.1,ha.2⟩)

end Sweep

end Mosaic

end PMix.Fixed
