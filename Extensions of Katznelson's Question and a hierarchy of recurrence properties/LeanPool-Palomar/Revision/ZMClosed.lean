module
public import Revision.ZMPowers

/-! A pointwise multiplication identity on a dense domain extends by taking two successive subsequences. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
theorem extend_mul {S : Set (E μ)} {u : E μ} (hu : u ∈ closure S)
    (A : E μ →L[ℝ] E μ) (f : Ω → ℝ)
    (h : ∀ x ∈ S, ∀ᵐ a ∂μ, A x a = f a * x a) : ∀ᵐ a ∂μ, A u a = f a * u a := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hu
  obtain ⟨b,hb,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have ht' := (A.continuous.tendsto u).comp (ht.comp hb.tendsto_atTop)
  obtain ⟨c,hc,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp ht').exists_seq_tendsto_ae
  have hh (n : ℕ) := h _ (hv (b (c n)))
  filter_upwards [h₁,h₂,ae_all_iff.mpr hh] with a ha hb' he
  have hh' := (ha.comp hc.tendsto_atTop).const_mul (f a)
  exact tendsto_nhds_unique hb' (hh'.congr' (Eventually.of_forall fun i => (he i).symm))
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
