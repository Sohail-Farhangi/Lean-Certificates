module

public import PCoeff.MosaicBuffer

/-! # All small labels are promoted, and the balance is exactly the observed loss -/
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


namespace Buffer
variable (h : Buffer p w L l)
include h

theorem walk : Walk p l p := by
  induction h with
  | nil => exact .nil _
  | next h _ ih => exact ih.append h.walk

theorem ready (hx : Prepared p w x v d L) :
    Prepared p w (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d [] := by
  induction h generalizing x v with
  | nil => simpa [product] using hx
  | next h _ ih =>
    simp only [product_append,← mulVec_mulVec]
    exact ih (h.next hx)

theorem closes (hp : p.Valid) (hx : Prepared p w x v d L) (z : Fin k → ℝ) :
    height p z ⬝ᵥ x -
      value p (product ℝ l *ᵥ x) (product ℝ l *ᵥ z) (product ℝ l *ᵥ v) (-d) =
        ledger p w x z v d L := by
  induction h generalizing x z v with
  | nil => simp [product,ledger,bill_nil hp hx.pos]
  | @next i L u b h _ ih =>
    rw [← h.keep hx,← ih (h.next hx),Matrix.dotProduct_mulVec,
      ← height_walk h.walk hp]
    simp only [product_append,← mulVec_mulVec]
end Buffer

end Mosaic

end PMix.Fixed
