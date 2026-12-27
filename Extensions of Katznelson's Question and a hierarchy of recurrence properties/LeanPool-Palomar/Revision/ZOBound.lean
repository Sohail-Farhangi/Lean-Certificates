module
public import Revision.ZOCommon
public import Revision.ZOTypical

/-! Convert the pathwise comparison into an estimate for the mean-square displacement. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Rotate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {V : Times} {P : Plane}
theorem integral_bound (hv : Windows V) (he : P.ergodic)
    {C : P.X → ℝ} (hc : Measurable C) (hci : Integrable C P.μ)
    {D : ℕ → P.X → ℝ} (hd : ∀ n, Measurable (D n)) (hdi : ∀ n, Integrable (D n) P.μ)
    (hx : ∀ᵐ z ∂P.μ, ∃ v : Pair → E, (∀ a b', ⟪v a,v b'⟫ = ⟪v (a+b 1),v (b'+b 1)⟫) ∧
      (∀ a, C (P.S a z) = ‖v a‖^2) ∧
      ∀ j a, D j (P.S a z) = ‖v (a + b j) - v a‖^2) :
    ∃ (n : ℕ → ℕ) (c : ℕ → ℝ), (∀ i, (n i : ℤ) ∈ V i) ∧ Tendsto c atTop (𝓝 0) ∧
      ∀ i, (∫ z, D (n i+1) z ∂P.μ) ≤ c i * (∫ z, C z ∂P.μ) := by
  obtain ⟨z,⟨v,hv',hC,hD⟩,ht⟩ := (hx.and (transport he hc hd)).exists
  obtain ⟨n,c,hn,hh,hg⟩ := uniform hv v hv'
  refine ⟨n,c,hn,hh,fun i => ?_⟩
  rw [← integral_const_mul]
  apply integral_mono_ae (hdi _) (hci.const_mul _)
  exact ht _ _ (fun a => by rw [hD,hC,Nat.cast_succ]; exact hg _ _)
end Rotate

end Katznelson.Lifting.Averaging.ZeroMean
end
