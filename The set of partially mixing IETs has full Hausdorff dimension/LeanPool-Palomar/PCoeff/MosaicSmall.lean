module

public import PCoeff.MosaicStride
public import PCoeff.MosaicStrip

/-! # A small piece lies entirely within a single period -/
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

variable {o : Fin k}


theorem Rail.small_end (h : Rail p w) (hx : ∀ i, 0 < x i) (hi : i ≠ w) :
    tip p.top x i ≤ period p w x := by
  by_contra! hn
  have ht : period p w x ∈ piece p.top x w := ⟨le_rfl,lt_add_of_pos_right _ (hx w)⟩
  have ht' : period p w x ∈ piece p.top x i := ⟨h.top_le hx i,hn⟩
  exact hi (piece_unique hx ht' ht (h.ok.2.2 i).1 (h.ok.2.2 w).1)

theorem Rail.small (h : Rail p w) (hx : ∀ i, 0 < x i) (hi : i ≠ w) :
    x i ≤ period p w x :=
  (le_add_of_nonneg_left (position_nonneg _ _ hx)).trans (h.small_end hx hi)

end Mosaic

end PMix.Fixed
