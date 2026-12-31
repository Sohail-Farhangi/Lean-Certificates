module

public import PCoeff.RankSample

/-! # Translation deficits for an ordered representative orbit -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge.Rank
variable {P Q : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}


theorem sample_next (T : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    sample T n (T a) = T ∘ sample T n a := by
  ext i
  exact (Function.iterate_succ_apply T i.val a).symm.trans (Function.iterate_succ_apply' T i.val a)

theorem aligned_le {P : Fin (n+1) → ℝ} {σ : Equiv.Perm (Fin (n+1))}
    (hh : March T P d) (hd : 0 ≤ d) (hi : Function.Injective (T ∘ P))
    (h : Aligned (T ∘ P) (P ∘ σ)) (j) : T (P j) ≤ P (σ j) := by
  have hp : Aligned (T ∘ P) (T ∘ P) := fun _ _ he ↦ he.le
  refine read hi h hp (fun t ↦ ?_) j
  change ∑ i, below t (P (σ i)) ≤ ∑ i, below t (T (P i))
  rw [Equiv.sum_comp σ (fun i ↦ below t (P i)),
    ← Equiv.sum_comp (finRotate (n+1)) (fun i ↦ below t (P i))]
  exact Finset.sum_le_sum fun i _ ↦ below_anti _ (hh.bounds hd i).1

theorem deficit (he : T^[n] a = a-d) (σ : Equiv.Perm (Fin n)) :
    ∑ i, (sample T n a (σ i) - T (sample T n a i)) = d := by
  rw [Finset.sum_sub_distrib,Equiv.sum_comp,← Finset.sum_sub_distrib]
  change ∑ i : Fin n, (T^[i.val] a - T (T^[i.val] a)) = d
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ T^[i] a - T (T^[i] a))]
  simp_rw [← Function.iterate_succ_apply']
  rw [Finset.sum_range_sub',he,Function.iterate_zero_apply]
  ring

end RankBand

end PMix.Fixed
