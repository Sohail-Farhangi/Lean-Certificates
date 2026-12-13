module

public import Szemeredi.SeedModel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Simultaneous approximation of seed events under both laws -/
@[expose] public section
noncomputable section
open Set MeasureTheory MeasurableSpace ProbabilityTheory Filter Szemeredi.Seeds
open scoped Topology
namespace Szemeredi.Simplex

variable {Ω I : Type*} [m₀ : MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} [IsFiniteMeasure μ]

theorem probability_limit (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (A : ℕ → I → Set Ω) (hA : ∀ n i, MeasurableSet (A n i))
    (h : ∀ᵐ x ∂μ, ∀ i, ∀ᶠ n in atTop, x ∈ A n i ↔ x ∈ E i) :
    Tendsto (fun n => μ.real (⋂ i, A n i)) atTop (𝓝 (μ.real (⋂ i, E i))) := by
  let f (n : ℕ) := (⋂ i, A n i).indicator (1 : Ω → ℝ)
  let g := (⋂ i, E i).indicator (1 : Ω → ℝ)
  have hc : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    filter_upwards [h] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_all.mpr hx] with n hn
    have he : x ∈ ⋂ i, A n i ↔ x ∈ ⋂ i, E i := by
      simp only [mem_iInter]
      exact forall_congr' hn
    by_cases hy : x ∈ ⋂ i, E i <;> simp [f,g,he,hy]
  have hb (n) : ∀ᵐ x ∂μ, ‖f n x‖ ≤ (1 : ℝ) := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ ⋂ i, A n i <;> simp [f,hx]
  have hm (n) : AEStronglyMeasurable (f n) μ :=
    (measurable_one.indicator (MeasurableSet.iInter (hA n))).aestronglyMeasurable
  have ht := tendsto_integral_of_dominated_convergence _ hm (integrable_const 1) hb hc
  simpa only [f,g,integral_indicator_one (MeasurableSet.iInter (hA _)),
    integral_indicator_one (MeasurableSet.iInter hE)] using ht

variable {J : Type*} (m : J → MeasurableSpace Ω)
    (cg : ∀ j, @CountablyGenerated Ω (m j)) (hm : ∀ j, m j ≤ m₀) (S : I → Set J)
    (E : I → Set Ω)

/-- Approximating with respect to the sum of the two laws avoids any
global absolute continuity assumption. -/
def test (ρ : Measure Ω) (n : ℕ) (i : I) :=
  {x | 1/2 < ρ[(E i).indicator (1 : Ω → ℝ) | filtration m cg hm (S i) n] x}

omit [Fintype I] in
theorem test_meas (ρ : Measure Ω) (n : ℕ) (i : I) :
    MeasurableSet[localField (level m cg n) (S i)] (test m cg hm S E ρ n i) :=
  stronglyMeasurable_condExp.measurable (measurableSet_Ioi (a := (1 : ℝ)/2))

theorem test_approx (ρ : Measure Ω) [IsFiniteMeasure ρ] (hμ : μ ≤ ρ)
    (hE : ∀ i, MeasurableSet[localField m (S i)] (E i)) :
    Tendsto (fun n => μ.real (⋂ i, test m cg hm S E ρ n i)) atTop (𝓝 (μ.real (⋂ i, E i))) := by
  have hg (i) : MeasurableSet (E i) := localField_le m hm _ _ (hE i)
  refine probability_limit E hg _ (fun n i =>
    (filtration m cg hm (S i)).le n _ (test_meas m cg hm S E ρ n i)) ?_
  apply ae_mono hμ
  refine ae_all_iff.mpr fun i => ?_
  have hint : Integrable ((E i).indicator (1 : Ω → ℝ)) ρ :=
    (integrable_const (1 : ℝ)).indicator (hg i)
  have ht := hint.tendsto_ae_condExp (ℱ := filtration m cg hm (S i))
    (by rw [filtration_full]; exact stronglyMeasurable_const.indicator (hE i))
  filter_upwards [ht] with x hx
  by_cases hy : x ∈ E i
  · rw [indicator_of_mem hy,Pi.one_apply] at hx
    exact (hx.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))).mono
      fun n hn => iff_of_true hn hy
  rw [indicator_of_notMem hy] at hx
  exact (hx.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).mono
    fun n hn => iff_of_false (not_lt.mpr hn.le) hy

end Szemeredi.Simplex
