module
public import Katznelson.CutAverage

/-! A sufficient finite criterion for uniqueness, using bounded predictors of test averages. The predictor is allowed to change at every cutoff. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

structure Moment {V : ℕ → ℕ} (u : ℕ → Stream V) (F : Stream V → ℝ) where
  predictor : ℕ → Profile → ℝ
  cont : ∀ i, Continuous (predictor i)
  B : ℝ
  bound : ∀ i p, |predictor i p| ≤ B
  error : ℕ → ℝ
  vanish : Tendsto error atTop (𝓝 0)
  compare : ∀ i, Envelope (move V) u (fun x => F x - predictor i (answer i x)) (error i)

variable {V : ℕ → ℕ} {u : ℕ → Stream V} {C : Model u}
   [MeasurableSpace (Stream V)] [BorelSpace (Stream V)] {p : Profile}
   {μ ν : ProbabilityMeasure C.space} {F : Stream V → ℝ}

def assigned (C : Model u) (p : Profile) (μ : ProbabilityMeasure C.space) :=
  Settles (fun i x => answer i x.val) p μ

theorem predicted (H : Moment u F) (hp : assigned C p μ) :
    Tendsto (fun i => ∫ x, H.predictor i (answer i x.val) - H.predictor i p ∂(μ : Measure C.space))
      atTop (𝓝 0) := by
  let f (i : ℕ) (x : C.space) := H.predictor i (answer i x.val) - H.predictor i p
  have hc (i : ℕ) : Continuous (f i) :=
    ((H.cont i).comp ((answer_cont i).comp continuous_subtype_val)).sub continuous_const
  have hb (i : ℕ) (x : C.space) : ‖f i x‖ ≤ H.B+H.B := by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (H.bound i _) (H.bound i _))
  have he : ∀ᵐ x ∂(μ : Measure C.space), Tendsto (fun i => f i x) atTop (𝓝 0) := by
    filter_upwards [hp] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with i hi
    simp [f,hi]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F:=f) (f:=fun _ => (0:ℝ)) (fun _ => H.B+H.B) (fun i => (hc i).aestronglyMeasurable)
      (integrable_const _) (fun i => Filter.Eventually.of_forall (hb i)) he

theorem expectation (H : Moment u F) (hc : Continuous F) (hμ : C.act.InvariantLaw μ)
    (hp : assigned C p μ) :
    Tendsto (fun i => H.predictor i p) atTop (𝓝 (∫ x, F x.val ∂(μ : Measure C.space))) := by
  have : CompactSpace (Stream V) := compact_stream
  let G (i : ℕ) (x : Stream V) := H.predictor i (answer i x)
  have hg (i : ℕ) : Continuous (G i) := (H.cont i).comp (answer_cont i)
  have hi (i : ℕ) : Integrable (fun x : C.space => G i x.val) (μ : Measure C.space) :=
    ((hg i).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (fun x : C.space => F x.val) (μ : Measure C.space) :=
    (hc.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let a (i : ℕ) := ∫ x, F x.val - G i x.val ∂(μ : Measure C.space)
  have ha : Tendsto a atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun i => ?_) H.vanish
    rw [Real.norm_eq_abs]
    exact Core.average_bound hμ (hc.sub (hg i)) (H.compare i)
  have ht := (tendsto_const_nhds (x:=∫ x, F x.val ∂(μ : Measure C.space))).sub (ha.add (predicted H hp))
  rw [zero_add,sub_zero] at ht
  apply ht.congr
  intro i
  change _ - (a i + (∫ x, G i x.val - H.predictor i p ∂(μ : Measure C.space))) = _
  rw [show a i = _ from integral_sub hi' (hi i),integral_sub (hi i) (integrable_const _),
    integral_const]
  simp

theorem unique (hm : ∀ F, Continuous F → Nonempty (Moment u F))
    (hμ : C.act.InvariantLaw μ) (hν : C.act.InvariantLaw ν)
    (hp : assigned C p μ) (hq : assigned C p ν) : μ = ν := by
  have : MetrizableSpace (Stream V) := metric_stream
  have : CompactSpace (Stream V) := compact_stream
  apply ProbabilityMeasure.toMeasure_injective
  apply (MeasurableEmbedding.subtype_coe C.closed.measurableSet).map_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]
  obtain ⟨H⟩ := hm f f.continuous
  exact tendsto_nhds_unique (expectation H f.continuous hμ hp)
    (expectation H f.continuous hν hq)

end Katznelson.Limit
end
