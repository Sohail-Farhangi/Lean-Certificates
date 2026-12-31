module

public import PCoeff.AbsoluteEnds

/-! # Four independent images in the quotient -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Edge Suspend

variable (h : Axis p a b A B)


def fourMap (a b i j : Fin k) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  (LinearMap.proj 0).smulRight (Pi.single a 1) +
  (LinearMap.proj 1).smulRight (Pi.single b 1) +
  (LinearMap.proj 2).smulRight (Pi.single i 1) +
  (LinearMap.proj 3).smulRight (Pi.single j 1)

theorem four_eval (a b i j t : Fin k) (v : Fin 4 → ℝ) :
    height p (fourMap a b i j v) t =
      v 0 * form p a t + v 1 * form p b t +
      v 2 * form p i t + v 3 * form p j t := by
  change row p (v 0 • Pi.single a 1 + v 1 • Pi.single b 1 +
    v 2 • Pi.single i 1 + v 3 • Pi.single j 1) t = _
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,basis_form]
  rfl

include h in
theorem Axis.four_ker (hi : i ∈ A) (hj : j ∈ A) (hne : form p i j ≠ 0)
    (v : Fin 4 → ℝ) (he : height p (fourMap a b i j v) = 0) : v = 0 := by
  have H (t : Fin k) := (four_eval (p:=p) a b i j t v).symm.trans (congrFun he t)
  have ha := H a
  have hb := H b
  have hi' := H i
  have hj' := H j
  rw [flip_form h.1 a i,flip_form h.1 a j] at ha
  rw [flip_form h.1 b i,flip_form h.1 b j] at hb
  rw [flip_form h.1 i j] at hi'
  simp only [self_form h.1,h.left_form h.2.1.symm,h.right_form h.2.1,
    h.left_form (h.mid hi).1,h.left_form (h.mid hj).1,h.right_form (h.mid hi).2,
    h.right_form (h.mid hj).2,Pi.zero_apply] at ha hb hi' hj'
  have h₂ : v 2 = 0 := (mul_eq_zero.mp (show v 2 * form p i j = 0 by
    linarith only [ha,hb,hj'])).resolve_right hne
  have h₃ : v 3 = 0 := (mul_eq_zero.mp (show v 3 * form p i j = 0 by
    linarith only [ha,hb,hi'])).resolve_right hne
  funext l
  fin_cases l <;> norm_num <;> linarith only [ha,hb,h₂,h₃]

end Order

end PMix.Fixed
