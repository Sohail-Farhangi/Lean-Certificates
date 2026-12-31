module

public import PCoeff.MosaicDiscrepancy
public import PCoeff.AbsoluteInterior

/-! # A nonconstant mark vanishing on the long letter -/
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

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


def Varied (w : Fin k) (z : Fin k → ℝ) :=
  z w = 0 ∧ ∃ i j, i ≠ w ∧ j ≠ w ∧ z i ≠ z j

theorem varied (h : Axis p o w A B) (he : A ≠ B) :
    ∃ τ, Varied w (height p τ) := by
  obtain ⟨i,hi,j,hj,hij⟩ := h.inner_pair he
  have ha := h.mid hi
  have hb := h.mid hj
  refine ⟨Pi.single i 1 - Pi.single o 1,?_,i,j,ha.2,hb.2,?_⟩
  · rw [← applied,sub_vecMul,applied,applied,Pi.sub_apply,← basis_form,← basis_form,
      flip_form h.1 w i,h.right_form ha.2,h.left_form h.2.1.symm]
    norm_num
  rw [← applied,sub_vecMul,applied,applied,Pi.sub_apply,Pi.sub_apply,← basis_form,
    ← basis_form,← basis_form,← basis_form,self_form h.1,h.left_form ha.1,h.left_form hb.1]
  exact fun hh ↦ hij (by linarith only [hh])

end Mosaic

end PMix.Fixed
