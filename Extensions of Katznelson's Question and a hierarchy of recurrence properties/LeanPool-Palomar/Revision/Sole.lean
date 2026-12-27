module
public import Revision.Intersection
public import Katznelson.Empirical

/-! Strict ergodicity of the limit by dense testing of the ambient shift. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


variable {X : Set Ω} (C : Record X)

include C in
theorem Record.avg_dense (F : C(Ω,ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ p > 0, ∃ c : ℝ, ∀ x ∈ X, |average p F x - c| ≤ ε := by
  obtain ⟨i,hi⟩ := (denseRange_denseSeq (ContinuousMap Ω ℝ)).exists_dist_lt F (half_pos he)
  obtain ⟨j,hj,h⟩ := ((eventually_ge_atTop i).and
    (err_small.eventually (gt_mem_nhds (by linarith : 0 < ε/4)))).exists
  obtain ⟨p,hp,c,hc⟩ := C.avg i j hj
  refine ⟨p,hp,c,fun x hx => ?_⟩
  have hb : |average p F x - average p (tests i) x| ≤ ε/2 :=
    mean_close hp _ _ (fun l => by
      rw [← Real.dist_eq]
      exact ((ContinuousMap.dist_apply_le_dist (σ l.val x)).trans hi.le))
  exact (abs_sub_le _ (average p (tests i) x) _).trans (by linarith [hc _ hx])

abbrev Record.T := σ.Restricted X C.inv

variable {μ ν : ProbabilityMeasure X}

theorem Record.into (hμ : C.T.InvariantLaw μ) (F : C(Ω,ℝ)) {p : ℕ} (hp : 0 < p)
    {ε c : ℝ} (h : ∀ x ∈ X, |average p F x - c| ≤ ε) :
    |(∫ x, F x.val ∂(μ : Measure X)) - c| ≤ ε := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  let f (i : Fin p) (x : X) := F (C.T i.val x).val
  have hf (i : Fin p) : Continuous (f i) :=
    F.continuous.comp (continuous_subtype_val.comp (C.T.cont _))
  have hi (i : Fin p) : (∫ x, f i x ∂(μ : Measure X)) = ∫ x, F x.val ∂(μ : Measure X) :=
    (hμ _).integral_comp (C.T.homeo i.val).measurableEmbedding (fun x => F x.val)
  have hc : Continuous (fun x : X => mean (fun i => f i x)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hf i)
  have hb := integral_bound (μ := (μ : Measure X)) (f:=fun x => mean (fun i => f i x))
    (c:=c) (ε:=ε) (fun x => h _ x.property)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [integral_mean f (fun i => (hf i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))] at hb
  simpa only [hi,mean_const hp] using hb

theorem Record.unique : ∃! μ, C.T.InvariantLaw μ := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  have : Nonempty X := C.nonempty.to_subtype
  obtain ⟨μ,hμ⟩ := C.T.invariant_exists
  refine ⟨μ,hμ,fun ν hν => ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply (MeasurableEmbedding.subtype_coe C.closed.measurableSet).map_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]
  let F : C(Ω,ℝ) := ⟨f,f.continuous⟩
  suffices ∀ ε : ℝ, 0 < ε → |(∫ x, F x.val ∂(ν : Measure X)) -
      (∫ x, F x.val ∂(μ : Measure X))| ≤ ε from by
    by_contra h
    have hp := abs_pos.mpr (sub_ne_zero.mpr h)
    exact (not_le.mpr (half_lt_self hp)) (this _ (half_pos hp))
  intro ε he
  obtain ⟨p,hp,c,h⟩ := C.avg_dense F (half_pos he)
  have ha := C.into hμ F hp h
  rw [abs_sub_comm] at ha
  exact (abs_sub_le _ c _).trans ((add_le_add (C.into hν F hp h) ha).trans (by linarith))

end Katznelson.ZeroCase
end
