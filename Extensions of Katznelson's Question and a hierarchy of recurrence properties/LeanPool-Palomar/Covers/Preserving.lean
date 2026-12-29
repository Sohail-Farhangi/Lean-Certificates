module
public import Revision.TMotion
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Invariance extends from the powers to their uniform closure. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X)

theorem int_cont : Continuous fun f : C(X,ℝ) => ∫ x, f x ∂(μ:Measure X) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul,Real.dist_eq,
    ← integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  rw [← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=(μ:Measure X)) (f:=fun x => f x - g x)
      (ae_of_all _ (fun x => by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist x)))

theorem closed_preserving : IsClosed {g : Motion X |
    MeasurePreserving g.home (μ : Measure X) μ} := by
  let K (f : C(X,ℝ)) := {g : Motion X | (∫ x, f (g.home x) ∂(μ:Measure X)) =
    ∫ x, f x ∂(μ:Measure X)}
  have hc : IsClosed (⋂ f, K f) := isClosed_iInter fun f =>
    isClosed_eq ((int_cont μ).comp ((ContinuousMap.continuous_postcomp f).comp
      (Motion.emb (Y:=X)).continuous.fst)) continuous_const
  convert hc using 1
  ext g
  constructor
  · intro h
    exact mem_iInter.mpr fun f => (show MeasurePreserving g.home (μ:Measure X) μ from h).integral_comp
      g.home.measurableEmbedding f
  intro h
  refine ⟨g.home.measurable,Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_⟩
  exact (integral_map g.home.measurable.aemeasurable
    f.continuous.aestronglyMeasurable).trans (mem_iInter.mp h f.toContinuousMap)

theorem preserves {g : Motion X}
    (hg : MeasurePreserving g.home (μ:Measure X) μ) {f : Motion X}
    (hf : f ∈ closure (Set.range fun n : ℕ => g ^ n)) :
    MeasurePreserving f.home (μ:Measure X) μ := by
  apply closure_minimal _ (closed_preserving μ) hf
  rintro _ ⟨n,rfl⟩
  change MeasurePreserving (g^n).home (μ:Measure X) μ
  induction n with
  | zero => rw [pow_zero]; exact MeasurePreserving.id _
  | succ n ih => rw [pow_succ]; exact ih.comp hg

end Katznelson.Eleven
end
