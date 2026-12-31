module

public import PCoeff.LoftTriangle

/-! # Quadratic refinement of the interval pairing -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open PMix.Window PMix.Fixed.Absolute.Frame Matrix
variable {w : Fin k} {A : Matrix (Fin k) (Fin k) ℝ}


theorem B_add (A : Matrix (Fin k) (Fin k) ℝ) (x y : Fin k → ℝ) :
    B A (x+y) (x+y) = B A x x + B A y y + B A x y + B A y x := by
  simp only [B,add_vecMul,add_dotProduct,dotProduct_add]
  ring

theorem Split.basic (h : Split p A) (x y : Fin k → ℝ) :
    B A x y - B A y x = Suspend.height p x ⬝ᵥ y := by
  rw [← applied,← h.diff,vecMul_sub,sub_dotProduct,vecMul_transpose,dotProduct_comm (A *ᵥ x),dotProduct_mulVec]
  rfl

def Q (A : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) := (∑ i, x i) - B A x x

theorem Split.shift {y : Fin k → ℝ} (h : Split p A) (hx : Grid x) (hy : Grid y)
    (hv : Suspend.height p x = 0) :
    ∃ t, Whole t ∧ Q A (x+y) = Q A x + Q A y + 2*t := by
  have he := h.basic x y
  rw [hv,zero_dotProduct] at he
  refine ⟨0 - B A x y,(show Whole 0 from ⟨0,by simp⟩).sub (h.whole_B hx hy),?_⟩
  simp only [Q,Pi.add_apply,Finset.sum_add_distrib,B_add]
  linarith only [he]

end Loft
end Relay
end RankBand
end PMix.Fixed
