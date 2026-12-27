module
public import Revision.WAverage
public import Revision.WUniform

/-! A single full-measure set of generic points for all continuous real observations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Generic
open TopologicalSpace
variable {X : Type} [TopologicalSpace X] (T : System X) (f : X → ℝ)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {μ : ProbabilityMeasure X}

variable [MetrizableSpace X]

theorem generic (h : T.ErgodicLaw μ) :
    ∀ᵐ x ∂(μ : Measure X), ∀ g : C(X,ℝ),
      Tendsto (avg T g x) atTop (𝓝 (∫ y, g y ∂(μ : Measure X))) := by
  let s := denseSeq C(X,ℝ)
  filter_upwards [ae_all_iff.mpr (fun i => scalar T _ (s i).continuous h)] with x hx
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨i,hi⟩ := (denseRange_denseSeq C(X,ℝ)).exists_dist_lt g
    (show 0 < ε/3 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hx i) _ (show 0 < ε/3 by positivity)] with n hn
  have ha := (avg_lip T g (s i) x n).trans_lt hi
  have hb := (int_lip (s i) g μ).trans_lt ((dist_comm _ _).trans_lt hi)
  exact (dist_triangle _ (avg T (s i) x n) _).trans_lt
    ((add_lt_add ha ((dist_triangle _ (∫ y, s i y ∂(μ : Measure X)) _).trans_lt
      (add_lt_add hn hb))).trans_le (by linarith))

theorem empirical (h : T.ErgodicLaw μ) :
    ∀ᵐ x ∂(μ : Measure X), Tendsto (T.orbitLaw (point x)) atTop (𝓝 μ) := by
  filter_upwards [generic T h] with x hx
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simp only [avg_eq]
  exact hx g.toContinuousMap

end Generic

end Katznelson.Lifting
end
