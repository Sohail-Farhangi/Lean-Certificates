module

public import PCoeff.AbsoluteEnds
public import PCoeff.TourExtreme
public import PCoeff.TourInterlude
public import PMix.AxisShear

/-! # Conjugating a transvection along an open path -/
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

open PMix.Wedge Absolute.Frame
variable {m : ℕ} {t : ℝ}


theorem atom_axis (i : Fin k) : atom i = axis i := by
  ext j
  simp [axis,atom,Pi.single_apply,eq_comm]

theorem bend_column (J : Square k) (u x : Row k) (t : ℝ) :
    bend J u t *ᵥ x = x + (t * pair J u x) • u := by
  rw [bend,add_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
  ext i
  simp [pair,mul_left_comm,mul_comm]

theorem bend_path (hp : p.Valid) (h : Walk p l q) (u : Row k) (t : ℝ) :
    product ℝ l * bend (form q) u t =
      bend (form p) (product ℝ l *ᵥ u) t * product ℝ l := by
  have he : ((product ℝ l *ᵥ u) ᵥ* form p) ᵥ* product ℝ l = u ᵥ* form q := by
    rw [applied,applied]
    exact (height_walk h hp u).symm
  rw [bend,bend,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_smul,Matrix.smul_mul,mul_vecMulVec,vecMulVec_mul,he]

theorem axis_pairing (hp : p.Valid) (i : Fin k) (x : Row k) :
    pair (form p) (axis i) x = - height p x i := by
  rw [pair,← Matrix.dotProduct_mulVec,axis_dot,column_form hp]
  rfl

end Order

end PMix.Fixed
