module
public import Revision.XIPrescribe

/-! Simultaneous interpolation on the configuration space with the congruence factor retained. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Polynomial

variable {I A : Type} [Fintype I] [CommRing A] [Algebra ℚ A]

theorem hermite (p : Polynomial A) (x : I → A)
    (hp : ∀ i, IsUnit (p.eval (x i))) (hm : ∀ i j, i ≠ j → IsUnit (x i - x j))
    (z : I → Jet A) :
    ∃ b : Polynomial A, ∀ i, jets (x i) (X + p*b) = z i := by
  classical
  let s (i : I) : Polynomial A := ∏ j ∈ univ.erase i, (X - C (x j)) ^ 3
  have hu (i : I) : IsUnit ((p * s i).eval (x i)) := by
    rw [eval_mul]
    apply (hp i).mul
    unfold s
    rw [Polynomial.eval_prod]
    exact IsUnit.prod_iff.mpr fun j hj => by
      rw [eval_pow,eval_sub,eval_X,eval_C]
      exact (hm i j (mem_erase.mp hj).1.symm).pow _
  choose q hq using fun i => prescribe_multiple (x i) _ (hu i) (z i - jets (x i) X)
  refine ⟨∑ i, s i * q i,?_⟩
  intro i
  rw [map_add,Finset.mul_sum,map_sum,Finset.sum_eq_single i]
  · rw [← mul_assoc,hq,add_sub_cancel]
  · intro j _ hne
    apply jets_cube
    refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
    exact Finset.dvd_prod_of_mem _ (mem_erase.mpr ⟨hne.symm,mem_univ _⟩)
  · simp


end Katznelson.Substitutions
end
