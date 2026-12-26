module

public import IET.ClockLaw
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Compactness and the law before quotienting

The compactness argument here works for every countable discrete
abelian group, without any freeness or finite-rank assumption.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory Mixing IET.Boundary QuotientAddGroup
open scoped Topology

variable {G Δ : Type*} [AddCommGroup G] [AddCommGroup Δ]

def transform (ν : ProbabilityMeasure (Phase G)) (a : G) : ℂ :=
  ∫ χ, wave a χ ∂(ν : Measure (Phase G))

theorem transform_continuous : Continuous (transform (G := G)) := by
  apply continuous_pi
  intro a
  apply continuous_iff_continuousAt.mpr
  intro ν
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (show Tendsto (fun p => p) (𝓝 ν) (𝓝 ν) from tendsto_id) (BoundedContinuousFunction.mkOfCompact (wave a))

variable [Countable G]

theorem transform_closed : Topology.IsClosedEmbedding (transform (G := G)) := by
  let _ : Countable (Multiplicative G) := Multiplicative.ofAdd.surjective.countable
  apply transform_continuous.isClosedEmbedding
  intro μ ν he
  exact Subtype.ext (moment_ext (μ := (μ : Measure (Phase G))) (ν := (ν : Measure (Phase G)))
    (fun a => congrFun he a))

variable (σ : Measure Frequency) [IsProbabilityMeasure σ]

/-- The prelimit phase distribution is the image of the spectral
probability under the actual integer heights. -/
def prelaw (b : G →+ ℤ) : ProbabilityMeasure (Phase G) :=
  ⟨σ.map (pull b), inferInstance⟩

omit [Countable G] in
theorem prelaw_moment (b : G →+ ℤ) (a : G) :
    transform (prelaw σ b) a = spectralFourier σ (.ofAdd (b a)) := by
  change (∫ χ, wave a χ ∂σ.map (pull b)) = _
  rw [integral_map (show Measurable (pull b) from (pull b).continuous.measurable).aemeasurable
    (wave a).continuous.aestronglyMeasurable]
  rfl

theorem compact_law {h : ℕ → G →+ ℤ} (hσ : Rajchman σ) (d : Dichotomy h) :
    ∃ ν : ProbabilityMeasure (Phase G),
      Tendsto (fun n => prelaw σ (h n)) atTop (𝓝 ν) ∧
      HasMoments σ h (AddMonoidHom.id G) (ν : Measure (Phase G)) := by
  have hex (a : G) : ∃ z : ℂ, Tendsto (fun n => spectralFourier σ (.ofAdd (h n a)))
      atTop (𝓝 z) := by
    rcases d.cases a with ⟨k,hk⟩ | he
    · refine ⟨spectralFourier σ (.ofAdd k), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hk] with n hn
      rw [hn]
    · exact ⟨0, Rajchman_escape hσ he⟩
  choose z hz using hex
  have ht : Tendsto (transform ∘ (fun n => prelaw σ (h n))) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro a
    simpa only [Function.comp_apply,prelaw_moment] using hz a
  obtain ⟨ν,rfl⟩ := transform_closed.isClosed_range.mem_of_tendsto ht
    (Eventually.of_forall (fun n => ⟨prelaw σ (h n),rfl⟩))
  exact ⟨ν,transform_closed.isEmbedding.tendsto_nhds_iff.mpr ht,hz⟩

/-- Identification of the weak limit on the unquotiented letter torus
with the pullback of any solution of the moment equations. -/
theorem weak_convergence {h : ℕ → G →+ ℤ} {π : G →+ Δ} {ν : Measure (Phase Δ)}
    [IsProbabilityMeasure ν] (hm : HasMoments σ h π ν) :
    Tendsto (fun n => prelaw σ (h n)) atTop
      (𝓝 (⟨ν.map (pull π),inferInstance⟩ : ProbabilityMeasure (Phase G))) := by
  apply transform_closed.isEmbedding.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro a
  simp only [Function.comp_apply, prelaw_moment]
  change Tendsto _ _ (𝓝 (∫ χ, wave a χ ∂ν.map (pull π)))
  rw [integral_map (show Measurable (pull π) from (pull π).continuous.measurable).aemeasurable
    (wave a).continuous.aestronglyMeasurable]
  exact hm a

end IET.Clock

end
