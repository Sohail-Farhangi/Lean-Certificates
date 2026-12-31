module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # A minimum principle for an additive drift

This argument uses only finite sums. It is helpful when an observable
of a word controls matrix size on its sublevel sets but its pointwise
one-step increments need not be positive.
-/
@[expose] public section
noncomputable section
open Finset
namespace PMix.Window

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {G : List ι → ℝ} {m a : ℝ}

structure StepMean (p : ι → ℝ) (G : List ι → ℝ) (a : ℝ) : Prop where
  pos : ∀ i, 0 < p i
  sum : ∑ i, p i = 1
  step : ∀ w, ∑ i, p i * G (i :: w) = a + G w

theorem StepMean.fall (h : StepMean p G a) (ha : a ≤ 0)
    (hm : ∀ w, m ≤ G w) (i : ι) (w : List ι) :
    p i * (G (i::w) - m) ≤ G w - m := by
  have hl := single_le_sum (s := univ) (f := fun j ↦ p j * (G (j::w) - m))
    (fun j _ ↦ mul_nonneg (h.pos j).le (sub_nonneg.mpr (hm _))) (mem_univ i)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,h.sum,one_mul,h.step] at hl
  linarith

theorem StepMean.near (h : StepMean p G a) (ha : a ≤ 0) (hm : ∀ w, m ≤ G w)
    (v : List ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ w, G w < m + η → G (v ++ w) < m + ε := by
  induction v generalizing ε with
  | nil => exact ⟨ε,hε,fun _ hh ↦ hh⟩
  | cons i v ih =>
    obtain ⟨η,hη,hv⟩ := ih (p i * ε) (mul_pos (h.pos i) hε)
    refine ⟨η,hη,?_⟩
    intro w hw
    rw [List.cons_append]
    have hl := (h.fall ha hm i (v++w)).trans_lt
      (show G (v++w) - m < p i * ε by linarith only [hv w hw])
    linarith only [lt_of_mul_lt_mul_left hl (h.pos i).le]

theorem StepMean.drift_of_escape (h : StepMean p G a)
    (low : BddBelow (Set.range G))
    (esc : ∀ C : ℝ, ∃ v, ∀ w, G w < C → C ≤ G (v ++ w)) : 0 < a := by
  by_contra! ha
  let m := sInf (Set.range G)
  have hl (w) : m ≤ G w := csInf_le low (Set.mem_range_self w)
  obtain ⟨v,hv⟩ := esc (m+1)
  obtain ⟨η,hη,hg⟩ := h.near ha hl v 1 zero_lt_one
  have hu : m < m + min η 1 := lt_add_of_pos_right _ (lt_min hη zero_lt_one)
  obtain ⟨_,⟨w,rfl⟩,hw⟩ := exists_lt_of_csInf_lt (Set.range_nonempty G) hu
  exact (hg w (by linarith only [hw,min_le_left η 1])).not_ge
    (hv w (by linarith only [hw,min_le_right η 1]))

end PMix.Window
