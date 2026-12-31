module

public import PCoeff.Bent

/-! # Testing absolute relations at the two extreme coordinates -/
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


variable (h : Axis p a b A B) {z : Fin k → ℝ}

include h
theorem Axis.extremes (hz : ∀ j, j ≠ a → j ≠ b → z j = 0) :
    height p z a = -z b ∧ ∀ i ∈ A, height p z i = z a - z b := by
  have hu (i : Fin k) (hi : i ≠ a) : Suspend.up p z i = z a := by
    have hm := (h.1.2.2 i).1
    have hn := h.1.1
    rw [h.2.2.1] at hm hn
    rw [Suspend.up,h.2.2.1,off_head hn hm hi hz]
  have hd (i : Fin k) (hi : i ≠ b) : dn p z i = -z b := by
    have hm := (h.1.2.2 i).2
    have hn := h.1.2.1
    rw [h.2.2.2] at hm hn
    rw [dn,h.2.2.2,off_head hn hm hi (fun j hj hj' ↦ hz j hj' hj)]
  constructor
  · rw [height_eq,hd _ h.2.1]
    simp [Suspend.up,h.2.2.1,position]
  intro i hi
  rw [height_eq,hu _ (h.mid hi).1,hd _ (h.mid hi).2,sub_eq_add_neg]

end Order

end PMix.Fixed
