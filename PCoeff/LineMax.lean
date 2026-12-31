module

public import PCoeff.LineAdd

/-! # Maxima and minima preserve the size of linear pieces -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}


theorem Line.max (h : Line n F) (g : Line n G) :
    Line n (fun x ↦ Max.max (F x) (G x)) := by
  refine ⟨fun x ↦ ?_,fun x y ↦ ?_,fun t ht x ↦ ?_⟩
  · rcases le_total (F x) (G x) with he|he
    · rw [max_eq_right he]; exact g.rep x
    rw [max_eq_left he]; exact h.rep x
  · have he := abs_le.mp (h.lip x y)
    have hf := abs_le.mp (g.lip x y)
    apply abs_le.mpr
    rcases le_total (F x) (G x) with hx|hx <;>
      rcases le_total (F y) (G y) with hy|hy <;>
      simp only [max_eq_right,max_eq_left,hx,hy] <;> constructor <;> linarith
  rw [h.scale t ht,g.scale t ht,mul_max_of_nonneg _ _ ht.le]

theorem Line.min (h : Line n F) (g : Line n G) :
    Line n (fun x ↦ Min.min (F x) (G x)) := by
  have he (x : Fin k → ℝ) : Min.min (F x) (G x) = -Max.max (-F x) (-G x) := by
    rcases le_total (F x) (G x) with hh|hh
    · rw [min_eq_left hh,max_eq_left (neg_le_neg hh),neg_neg]
    rw [min_eq_right hh,max_eq_right (neg_le_neg hh),neg_neg]
  simp_rw [he]
  exact (h.neg.max g.neg).neg

theorem Line.pos (h : Line n F) : Line n (fun x ↦ Max.max (F x) 0) :=
  h.max ((zero_line _).mono (Nat.zero_le n))

end Pencil

end PMix.Fixed
