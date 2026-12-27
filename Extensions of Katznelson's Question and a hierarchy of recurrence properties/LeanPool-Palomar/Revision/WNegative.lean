module
public import Revision.WBounded
public import Revision.WMax

/-! Almost sure upper boundedness of the sums of a continuous observation of negative mean. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Generic
open TopologicalSpace
variable {X : Type} [TopologicalSpace X] (T : System X) (f : X → ℝ)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {μ : ProbabilityMeasure X}

theorem negative (hf : Continuous f) (h : T.ErgodicLaw μ) (hn : (∫ x, f x ∂(μ : Measure X)) < 0) :
    ∀ᵐ x ∂(μ : Measure X), ∃ M : ℝ, ∀ n : ℕ, ∑ i ∈ Finset.range n, f (T i x) ≤ M := by
  have hm : MeasurableSet (controlled T f) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
      (isClosed_le (peak_cont T f hf n) continuous_const).measurableSet
  rcases h.2 _ hm (fun j => by rw [System.invariant_set (invariant T f) j]) with h0|h1
  · have hh : ∀ᵐ x ∂(μ : Measure X), x ∉ controlled T f :=
      ae_iff.mpr (by simpa only [not_not] using! h0)
    have he : ∫ x in ⋃ n, high T f n, f x ∂(μ : Measure X) = ∫ x, f x ∂(μ : Measure X) := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hh] with x hx hx'
      exact (hx ((iff_controlled T f x).mpr
        ⟨0,fun n => not_lt.mp fun hn => hx' (Set.mem_iUnion.mpr ⟨n,hn⟩)⟩)).elim
    have hp := maximal T f hf h.1
    rw [he] at hp
    exact (hn.not_ge hp).elim
  · have hh : ∀ᵐ x ∂(μ : Measure X), x ∈ controlled T f := ae_iff.mpr h1
    filter_upwards [hh] with x hx
    obtain ⟨M,hM⟩ := (iff_controlled T f x).mp hx
    exact ⟨M,fun n => (sum_le T f n x).trans (hM n)⟩

end Generic

end Katznelson.Lifting
end
