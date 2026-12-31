module

public import PMix.Exchange
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Changing the origin: the linear map on widths (Section 12)
The two rightmost lengths after splitting, in order, are the displacement
and the former last length. The map is invertible even when the displacement
exceeds that last length. -/

@[expose] public section
noncomputable section
open Set

namespace PMix
namespace Origin

variable {n : ℕ}

def small (i : Fin (n+1)) : Fin (n+3) := i.castSucc.castSucc

def extra (n : ℕ) : Fin (n+3) := (Fin.last (n+1)).castSucc

theorem small_eq (i : Fin (n+1)) : i.castSucc.castSucc = small i := rfl

theorem extra_eq (n : ℕ) : (Fin.last (n+1)).castSucc = extra n := rfl

def split (x : Fin (n+2) → ℝ) (b : ℝ) : Fin (n+3) → ℝ :=
  Fin.snoc (Fin.snoc (fun i : Fin (n+1) ↦ x i.castSucc - if i = 0 then b else 0) b)
    (x (Fin.last (n+1)))

def merge (y : Fin (n+3) → ℝ) : Fin (n+2) → ℝ :=
  Fin.snoc (fun i : Fin (n+1) ↦ y (small i) + if i = 0 then y (extra n) else 0)
    (y (Fin.last (n+2)))

def recover (y : Fin (n+3) → ℝ) : (Fin (n+2) → ℝ) × ℝ := (merge y, y (extra n))

@[simp] theorem split_small (x : Fin (n+2) → ℝ) (b : ℝ) (i : Fin (n+1)) :
    split x b (small i) = x i.castSucc - if i = 0 then b else 0 := by
  simp [small, split]

@[simp] theorem split_extra (x : Fin (n+2) → ℝ) (b : ℝ) :
    split x b (extra n) = b := by simp [extra, split]

@[simp] theorem split_last (x : Fin (n+2) → ℝ) (b : ℝ) :
    split x b (Fin.last (n+2)) = x (Fin.last (n+1)) := by simp [split]

@[simp] theorem recover_split (x : Fin (n+2) → ℝ) (b : ℝ) :
    recover (split x b) = (x,b) := by
  refine Prod.ext ?_ (split_extra x b)
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [recover, merge]
  · simp [recover, merge]

theorem split_sum (x : Fin (n+2) → ℝ) (b : ℝ) :
    ∑ i, split x b i = ∑ i, x i := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc x]
  simp only [small_eq, extra_eq, split_small, split_extra, split_last,
    Finset.sum_sub_distrib]
  simp

theorem normalized {x : Fin (n+2) → ℝ} {b : ℝ}
    (hx : Normalized x) (hb : 0 < b) (hb' : b < x 0) : Normalized (split x b) := by
  refine ⟨?_, (split_sum x b).trans hx.2⟩
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using hx.1 (Fin.last (n+1))
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · exact (split_extra x b).symm ▸ hb
  change 0 < split x b (small k)
  rw [split_small]
  split
  · next h => subst k; exact sub_pos.mpr hb'
  · simpa using hx.1 k.castSucc

theorem differentiable_recover : Differentiable ℝ (recover (n := n)) := by
  unfold recover
  refine Differentiable.prodMk ?_ (differentiable_apply _)
  apply differentiable_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [merge, Fin.snoc_last]
    exact differentiable_apply _
  · simp only [merge, Fin.snoc_castSucc]
    by_cases h : j = 0 <;> simp only [h, ite_true, ite_false] <;> fun_prop

theorem dimH_recover (s : Set (Fin (n+3) → ℝ)) : dimH (recover '' s) ≤ dimH s :=
  differentiable_recover.differentiableOn.dimH_image_le

end Origin
end PMix
