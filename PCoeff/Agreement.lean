module

public import PCoeff.Independent

/-! # Probability of matching a prescribed set of sites -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Radial
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Law ι} {L : ℝ}

namespace Independent
variable [DecidableEq ι] {σ : ι → Type*} [∀ i, Fintype (σ i)] (R : ∀ i, Law (σ i))


def agree (s : Finset ι) (x y : ∀ i, σ i) := ∀ i ∈ s, x i = y i

variable (s : Finset ι) (x : ∀ i, σ i)

def checked (i : ι) (a : σ i) :=
  if i ∈ s → x i = a then (R i).w a else 0

omit [Fintype ι] in
theorem checked_sum (i : ι) :
    (∑ a, checked R s x i a) = if i ∈ s then (R i).w (x i) else 1 := by
  by_cases hi : i ∈ s
  · simp [checked,hi]
  simp [checked,hi,Law.one]

theorem checked_prod (y : ∀ i, σ i) :
    (∏ i, checked R s x i (y i)) =
      (law R).w y * ({a | agree s x a}.indicator fun _ ↦ (1:ℝ)) y := by
  by_cases h : agree s x y
  · rw [Set.indicator_of_mem (show y ∈ {a | agree s x a} from h),mul_one]
    exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left (h i)
  rw [Set.indicator_of_notMem (show y ∉ {a | agree s x a} from h),mul_zero]
  unfold agree at h
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (ite_eq_right (fun h' ↦ he (h' hi)))

theorem prob_agree :
    (law R).prob {y | agree s x y} = ∏ i ∈ s, (R i).w (x i) := by
  have he := Fintype.prod_sum (checked R s x)
  simp only [checked_sum,checked_prod] at he
  rw [← Finset.prod_filter] at he
  simpa [Law.prob,Law.avg] using he.symm

end Independent

end Radial

end PMix.Fixed
