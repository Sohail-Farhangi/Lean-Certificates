module

public import PCoeff.MosaicPromote

/-! # Iterating label promotions in top order -/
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


theorem Promote.next (h : Promote p w i L l) (hx : Prepared p w x v d (i::L)) :
    Prepared p w (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d L := by
  obtain ⟨_,_,_,_,ha,hb,hc,rfl⟩ := h
  simp only [product_append,← mulVec_mulVec]
  exact ha.settled (hb.settled (hc.settled hx))

theorem Promote.keep (h : Promote p w i L l) (hx : Prepared p w x v d (i::L))
    (z : Fin k → ℝ) :
    ledger p w (product ℝ l *ᵥ x) (product ℝ l *ᵥ z) (product ℝ l *ᵥ v) d L =
    ledger p w x z v d (i::L) := by
  obtain ⟨_,_,_,_,ha,hb,hc,rfl⟩ := h
  simp only [product_append,← mulVec_mulVec]
  rw [ha.preserve (hb.settled (hc.settled hx)),hb.preserve (hc.settled hx),hc.preserve hx]

inductive Buffer (p : Rows (Fin k)) (w : Fin k) :
    List (Fin k) → List (Arrow (Fin k)) → Prop
  | nil : Buffer p w [] []
  | next {i L u b} : Promote p w i L u → Buffer p w L b → Buffer p w (i::L) (b++u)

theorem buffer (h : Rail p w) (ht : p.top = (U++L)++[w]) :
    ∃ l, Buffer p w L l := by
  induction L generalizing U with
  | nil => exact ⟨_,.nil⟩
  | cons i L ih =>
    obtain ⟨u,hu⟩ := promote h ht
    obtain ⟨b,hb⟩ := ih (U := U++[i]) (by simpa using ht)
    exact ⟨_,.next hu hb⟩

end Mosaic

end PMix.Fixed
