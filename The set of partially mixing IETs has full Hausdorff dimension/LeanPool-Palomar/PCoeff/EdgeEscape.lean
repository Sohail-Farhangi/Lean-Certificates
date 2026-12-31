module

public import PCoeff.EdgeDuration
public import PCoeff.EdgeScale

/-! # A short roof comparison cannot also have a short jump at exit -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}

variable {s : ℝ} {L : List (Fin k)}


theorem escape (h : Walk p l q) (hp : p.Valid) (hx : Widths l x y)
    (hz : ∀ i, 0 < height q (undo l z) i)
    (ht : ∀ i, height p z ⬝ᵥ v < height q (undo l z) i)
    (hh : 0 < value p x z v s) :
    ∃ i, y i < |s| := by
  by_contra! hs
  have he := conserve h hp hx (undo l z) (undo l v) hs
  rw [cancel h,cancel h] at he
  obtain ⟨i,hi⟩ := duration_of_value (h.valid hp) hz (hh.trans_eq he)
  rw [undo_height h hp,← dotProduct_mulVec,cancel h,← undo_height h hp] at hi
  exact (ht i).not_ge hi

end Edge

end PMix.Fixed
