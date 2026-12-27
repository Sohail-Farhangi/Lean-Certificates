module
public import Revision.ZMMult

/-! Geometric decay of powers obtained by iterating a pointwise formula on an invariant subspace. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable [IsProbabilityMeasure μ]

theorem multiplier_small (K : Submodule ℝ (E μ)) (h1 : (1 : B μ).vec ∈ K)
    (A : E μ →L[ℝ] E μ) (hA : ∀ x, A x ∈ K)
    (h : ∀ x, ‖A x‖ ≤ (1/2:ℝ)*‖x‖)
    (f : Ω → ℝ) (hf : ∀ x ∈ K, ∀ᵐ a ∂μ, A x a = f a * x a) :
    ∀ᵐ a ∂μ, ‖f a‖ ≤ 1 := by
  let v (n : ℕ) := A^[n] ((1 : B μ).vec)
  have hs (n : ℕ) : v (n+1) = A (v n) := iterate_succ_apply' _ _ _
  have hm (n : ℕ) : v n ∈ K := by
    cases n with
    | zero => exact h1
    | succ k => rw [hs]; exact hA _
  refine witness_bound v f ?_ (contract v (fun n => by rw [hs]; exact h _))
  intro n
  induction n with
  | zero =>
    filter_upwards [(1 : B μ).ae,B.one μ] with a ha hb
    rw [pow_zero]
    exact ha.trans hb
  | succ n ih =>
    rw [hs]
    filter_upwards [hf _ (hm n),ih] with a ha hb
    rw [ha,hb,pow_succ']
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
