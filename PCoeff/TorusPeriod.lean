module

public import PCoeff.Bent
public import PCoeff.EdgeFinite

/-! # Collapse of the interior labels to one branch of a rotation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Torus
open PMix.Rauzy PMix.Fixed.Order Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {a b i : Fin k} {A : List (Fin k)}
  {x y z v : Fin k → ℝ} {r s t : ℝ} {u w : List (Fin k)}


def period (A : List (Fin k)) (i : Fin k) (x : Fin k → ℝ) := x i + spanLen A x

def gap (a b : Fin k) (A : List (Fin k)) (m n : ℕ) (x : Fin k → ℝ) :=
  m * period A b x - n * period A a x

variable (h : Axis p a b A A)

include h

theorem left_loc (x : Fin k → ℝ) :
    position p.top x a = 0 ∧ position p.bottom x a = period A b x := by
  have hh : a ∉ A := fun hi ↦ (h.mid hi).1 rfl
  rw [h.2.2.1,h.2.2.2]
  simp [position,h.2.1,position_at _ _ hh,period]

theorem right_loc (x : Fin k → ℝ) :
    position p.top x b = period A a x ∧ position p.bottom x b = 0 := by
  have hh : b ∉ A := fun hi ↦ (h.mid hi).2 rfl
  rw [h.2.2.1,h.2.2.2]
  simp [position,h.2.1.symm,position_at _ _ hh,period]

theorem full (x : Fin k → ℝ) :
    ∑ i, x i = period A a x + x b := by
  rw [← spanLen_full h.1.1 (fun i ↦ (h.1.2.2 i).1),h.2.2.1]
  simp [spanLen,period,add_assoc]

theorem letter (i : Fin k) (x : Fin k → ℝ) :
    p.jump x i = gap a b A (if i = b then 0 else 1) (if i = a then 0 else 1) x := by
  by_cases hi : i = a
  · subst i
    rw [Rows.jump,(left_loc h x).1,(left_loc h x).2]
    simp [gap,h.2.1]
  by_cases hj : i = b
  · subst i
    rw [Rows.jump,(right_loc h x).1,(right_loc h x).2]
    simp [gap,hi]
  obtain ⟨ht,hb⟩ := h.positions (h.mem hi hj).1 x
  simp [Rows.jump,ht,hb,gap,hi,hj,period]

end Torus

end PMix.Fixed
