module

public import PCoeff.TourShear
public import PCoeff.TourEnds

/-! # Transvections at the extreme letters -/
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


include h

theorem Axis.top_ray (m : ℕ) :
    ∃ l, Walk p l p ∧ product ℝ l = bend (form p) (axis b) (-(m:ℝ)) := by
  obtain ⟨l,hl,he⟩ := h.top_power m
  refine ⟨l,hl,cols_ext fun x ↦ ?_⟩
  rw [he,atom_axis,bend_column,axis_pairing h.1,height_eq,h.upper,dn,h.2.2.2,
    position,ite_eq_left rfl,neg_zero,add_zero,neg_mul_neg]

theorem Axis.bot_ray (m : ℕ) :
    ∃ l, Walk p l p ∧ product ℝ l = bend (form p) (axis a) (m:ℝ) := by
  obtain ⟨l,hl,he⟩ := h.bot_power m
  refine ⟨l,hl,cols_ext fun x ↦ ?_⟩
  rw [he,atom_axis,bend_column,axis_pairing h.1,height_eq,h.lower,Suspend.up,h.2.2.1,
    position,ite_eq_left rfl,zero_add,neg_neg]

end Order

end PMix.Fixed
