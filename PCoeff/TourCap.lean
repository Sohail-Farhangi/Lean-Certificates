module

public import PCoeff.TourEndRay

/-! # Identifying the closing top sweep -/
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


def cap (p : Rows (Fin k)) (b : Fin k) := bend (form p) (axis b) (-1)

include h

theorem Axis.cap_eq :
    product ℝ (arrows .top b (B++[a]).reverse) = cap p b := by
  have hn := h.1.2.1
  rw [h.2.2.2] at hn
  have hb : b ∉ (B++[a]).reverse := by
    simpa only [List.mem_reverse] using (List.nodup_cons.mp hn).1
  apply cols_ext
  intro x
  rw [cap,run_apply _ hb,atom_axis,bend_column,axis_pairing h.1,height_eq,h.upper,dn,h.2.2.2,
    position,ite_eq_left rfl,neg_zero,add_zero,neg_mul_neg,one_mul]
  simp [spanLen,add_comm]

theorem Axis.cap_axis :
    cap p b *ᵥ axis a = axis a + axis b := by
  have he : pair (form p) (axis b) (axis a) = -1 := by
    rw [pair,dot_axis,axis,single_vecMul,one_smul,row_apply,h.right_form h.2.1]
  rw [cap,bend_column,he,neg_mul_neg,one_mul,one_smul]

end Order

end PMix.Fixed
