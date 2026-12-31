module

public import PCoeff.LineBase

/-! # Sums, differences and integral coefficients -/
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


theorem eval_add (a b : Fin k → ℤ) (x : Fin k → ℝ) :
    eval (a+b) x = eval a x + eval b x := by
  simp [eval,add_mul,sum_add_distrib]

theorem eval_neg (a : Fin k → ℤ) (x : Fin k → ℝ) :
    eval (-a) x = -eval a x := by simp [eval,sum_neg_distrib]

theorem Bound.add (ha : Bound m a) (hb : Bound n b) : Bound (m+n) (a+b) := by
  intro i
  rw [Pi.add_apply,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (ha _) (hb _))

theorem Line.add (h : Line m F) (g : Line n G) : Line (m+n) (fun x ↦ F x + G x) := by
  refine ⟨fun x ↦ ?_,fun x y ↦ ?_,fun t ht x ↦ by rw [h.scale t ht,g.scale t ht,mul_add]⟩
  · obtain ⟨a,ha,he⟩ := h.rep x
    obtain ⟨b,hb,hf⟩ := g.rep x
    exact ⟨a+b,ha.add hb,by rw [eval_add,he,hf]⟩
  rw [add_sub_add_comm,Nat.cast_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.lip x y) (g.lip x y))

theorem Line.neg (h : Line n F) : Line n (fun x ↦ -F x) := by
  refine ⟨fun x ↦ ?_,fun x y ↦ ?_,fun t ht x ↦ by rw [h.scale t ht,mul_neg]⟩
  · obtain ⟨a,ha,he⟩ := h.rep x
    exact ⟨-a,fun i ↦ by simpa using ha i,by rw [eval_neg,he]⟩
  rw [neg_sub_neg,abs_sub_comm]
  exact h.lip x y

theorem Line.sub (h : Line m F) (g : Line n G) : Line (m+n) (fun x ↦ F x - G x) :=
  h.add g.neg

end Pencil

end PMix.Fixed
