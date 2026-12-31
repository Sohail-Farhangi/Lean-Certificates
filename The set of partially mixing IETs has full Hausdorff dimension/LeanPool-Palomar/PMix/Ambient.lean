module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Hausdorff dimension in normalized length coordinates

The affine chart completing the leading coordinate and its inverse on the
normalizing hyperplane are restrictions of differentiable maps. Thus one may
pass between all `k` lengths and the last `k-1` lengths without changing
Hausdorff dimension, even for nonmeasurable parameter sets.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace PMix

variable {n : ℕ}

/-- Finite product coordinates have the same Hausdorff dimension whether
measured with the Euclidean norm in the paper or the default sup norm. -/
theorem dimH_euclidean (s : Set (Fin n → ℝ)) :
    dimH ((EuclideanSpace.equiv (Fin n) ℝ).symm '' s) = dimH s :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.dimH_image s

/-- Complete a list of free lengths to have sum one. No positivity is needed. -/
noncomputable def prependLength (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (1 - ∑ i, x i) x

theorem sum_prependLength (x : Fin n → ℝ) : ∑ i, prependLength x i = 1 := by
  simp [prependLength, Fin.sum_univ_succ]

theorem prependLength_tail {x : Fin (n + 1) → ℝ} (hx : ∑ i, x i = 1) :
    prependLength (Fin.tail x) = x := by
  rw [Fin.sum_univ_succ] at hx
  have h : (1 : ℝ) - ∑ i, Fin.tail x i = x 0 := sub_eq_iff_eq_add.mpr hx.symm
  rw [prependLength, h, Fin.cons_self_tail]

theorem differentiable_prependLength : Differentiable ℝ (prependLength (n := n)) := by
  unfold prependLength
  fun_prop

theorem dimH_prependLength (s : Set (Fin n → ℝ)) : dimH (prependLength '' s) = dimH s := by
  refine le_antisymm differentiable_prependLength.differentiableOn.dimH_image_le ?_
  let drop : (Fin (n + 1) → ℝ) → Fin n → ℝ := fun x i => x i.succ
  have hd : Differentiable ℝ drop := differentiable_pi.mpr fun i => differentiable_apply i.succ
  refine (dimH_mono ?_).trans (hd.differentiableOn (s := prependLength '' s)).dimH_image_le
  intro x hx
  exact ⟨prependLength x, mem_image_of_mem _ hx, Fin.tail_cons _ _⟩

theorem dimH_sum_one (k : ℕ) (hk : 1 ≤ k) :
    dimH {x : Fin k → ℝ | ∑ i, x i = 1} = ((k - 1 : ℕ) : ℝ≥0∞) := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ n =>
    have h : {x : Fin (n + 1) → ℝ | ∑ i, x i = 1} =
        prependLength '' (univ : Set (Fin n → ℝ)) := by
      apply Subset.antisymm
      · exact fun x hx => ⟨Fin.tail x, mem_univ _, prependLength_tail hx⟩
      · rintro _ ⟨x, _, rfl⟩
        exact sum_prependLength x
    rw [h, dimH_prependLength, Real.dimH_univ_pi_fin, Nat.add_sub_cancel]

theorem dimH_sum_one_le (k : ℕ) (hk : 1 ≤ k) :
    dimH {x : Fin k → ℝ | ∑ i, x i = 1} ≤ ((k - 1 : ℕ) : ℝ≥0∞) :=
  (dimH_sum_one k hk).le

end PMix
