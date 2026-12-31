module

public import PCoeff.ScorePencil
public import PCoeff.AbsoluteInterior

/-! # Single-coordinate probes of the score -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)

namespace Bridge
variable {I : Marks p} (Z : Bridge p A J I)

open Incidence


theorem probe (p : Rows (Fin k)) (i j : Fin k) :
    height p (atom i) j = Suspend.form p i j := by
  rw [basis_form,show atom i = Pi.single i (1:ℝ) by ext; simp [atom,Pi.single_apply]]

theorem top_probe (h : Axis p o w U V) (hi : i ≠ w) :
    height p (atom i) w = 1 := by
  rw [probe,flip_form h.1 w i,h.right_form hi,neg_neg]

theorem period_probe (h : Axis p o w U V) (hi : i ≠ w) :
    period p w (atom i) = 1 := by
  have he := top_probe h hi
  rw [height_eq,Suspend.up,dn,h.2.2.2,show position (w::(V++[o])) (atom i) w = 0 by simp [position],neg_zero,add_zero] at he
  exact he

theorem small_probe (h : Axis p o w U V) (hi : i ∈ U) (hj : j ∈ U) :
    keyRow p o w j (atom i) = Suspend.form p i j - 1 := by
  rw [keyRow,top_probe h (h.mid hi).2,probe,flag,ite_eq_right (h.mid hj).1]
  simp

theorem first_probe (h : Axis p o w U V) (hi : i ∈ U) :
    keyRow p o w o (atom i) = -1 := by
  rw [keyRow,probe,flip_form h.1 o i,h.left_form (h.mid hi).1,flag,ite_eq_left rfl]
  simp

end Bridge

end Mosaic

end PMix.Fixed
