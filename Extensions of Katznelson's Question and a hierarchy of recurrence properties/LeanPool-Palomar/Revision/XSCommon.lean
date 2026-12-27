module
public import Revision.XSCoefficients
public import Revision.AComplexLemma

/-! Lemma 21.2 as one finitely supported probability on the window, with a single coefficient at each time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight

theorem finite_weight_21_2 {V : Times} (h : Windows V) {ι : Type} [Fintype ι]
    (P : ι → Plane) (hj : ∀ i, Joint (P i)) (x : ∀ i, (P i).HC) (r : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (S : Finset ℤ) (w : ℤ → ℝ), ↑S ⊆ V r ∧ (∀ t, 0 ≤ w t) ∧
      (∀ t ∉ S, w t = 0) ∧ (∑ t ∈ S, w t) = 1 ∧
      ∀ i, ‖(∑ t ∈ S, w t • (P i).CU (b t) (x i)) - (P i).CP.proj (x i)‖ < ε := by
  obtain ⟨α,ha,hs⟩ := lemma21_2_complex h P hj x r he
  refine ⟨α.sites,α.coeff,α.supported ha,α.nonneg,α.outside,α.sum_coeff,fun i => ?_⟩
  rw [α.as_sum (fun t => (P i).CU (b t) (x i)),← dist_eq_norm]
  exact hs i

end Katznelson.Lifting.Averaging
end
