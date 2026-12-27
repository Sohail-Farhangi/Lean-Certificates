module
public import Revision.XSPlacement

/-! Compress the repeated time labels of a finite probability into one coefficient per integer. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight

namespace Weight
variable (α : Weight)

def sites : Finset ℤ := Finset.univ.image α.t

def coeff (n : ℤ) : ℝ := ∑ i with α.t i = n, α.w i

theorem member (i : α.I) : α.t i ∈ α.sites :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem supported {V : Set ℤ} (h : α.On V) : ↑α.sites ⊆ V := by
  intro n hn
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
  exact h i

theorem nonneg (n : ℤ) : 0 ≤ α.coeff n :=
  Finset.sum_nonneg fun i _ => α.nn i

theorem outside (n : ℤ) (h : n ∉ α.sites) : α.coeff n = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact (h ((Finset.mem_filter.mp hi).2 ▸ α.member i)).elim

theorem sum_coeff : ∑ n ∈ α.sites, α.coeff n = 1 :=
  (Finset.sum_fiberwise_of_maps_to (fun i _ => α.member i) α.w).trans α.mass

theorem as_sum {E : Type} [AddCommGroup E] [Module ℝ E] (f : ℤ → E) :
    ∑ n ∈ α.sites, α.coeff n • f n = α.avg f := by
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (fun i _ => α.member i)
    (fun i => α.w i • f (α.t i)))
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

end Weight

end Katznelson.Lifting.Averaging
end
