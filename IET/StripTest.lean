module
public import IET.BoundaryFourier
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Recovering a restricted Fourier coefficient after a countable average

The averaging argument will be applied after modulation by an excluded
frequency. Fourier cancellation on the image of a map S implies cancellation
also for bounded measurable tests pulled back by S.
-/

@[expose] public section
open MeasureTheory Filter Set Mixing
open scoped Topology Mixing

namespace IET.Strip

open IET.Boundary

variable {G : Type*} [CommGroup G] [Countable G]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem integral_pull_zero {f : X → ℂ} (hf : Integrable f μ)
    {S : X → DiscreteDual G} (hS : Measurable S)
    (h : ∀ g : G, (∫ x, f x * dualCharacters g (S x) ∂μ) = 0)
    {s : Set (DiscreteDual G)} (hs : MeasurableSet s) :
    ∫ x, f x * s.indicator (fun _ => (1 : ℂ)) (S x) ∂μ = 0 := by
  have hi (p : C(DiscreteDual G, ℂ)) :
      Integrable (fun x => f x * p (S x)) μ :=
    hf.mul_bdd (p.continuous.measurable.comp hS).aestronglyMeasurable
      (.of_forall fun x => p.norm_coe_le_norm _)
  have hpz : ∀ p ∈ Submodule.span ℂ (Set.range dualCharacters),
      (∫ x, f x * p (S x) ∂μ) = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨k,rfl⟩ := hp
      exact h k
    | zero => simp
    | add p q _ _ hp hq =>
      simp only [ContinuousMap.add_apply, mul_add, integral_add (hi p) (hi q), hp, hq, add_zero]
    | smul c p _ hp =>
      simp only [ContinuousMap.smul_apply, mul_smul_comm, integral_smul, hp, smul_zero]
  let ν := μ.withDensity (fun x => ENNReal.ofReal ‖f x‖)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hf.norm.2
  let ρ := ν.map S
  have hd := (ContinuousMap.toLp_denseRange (p := 1) ℂ ρ ℂ ENNReal.one_ne_top).comp
    (denseRange_dualCharacterSpan (G := G)).denseRange_val (ContinuousMap.toLp 1 ρ ℂ).continuous
  let w := s.indicator (fun _ => (1 : ℂ))
  have hw : Integrable w ρ := (integrable_const _).indicator hs
  have hmeas : Measurable w := measurable_const.indicator hs
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_lt_add
  intro ε hε
  rw [zero_add]
  obtain ⟨⟨p, hp⟩, he⟩ := Metric.denseRange_iff.mp hd (hw.toL1 w) _ hε
  change dist (hw.toL1 w) (ContinuousMap.toLp 1 ρ ℂ p) < ε at he
  rw [dist_eq_norm, L1.norm_eq_integral_norm] at he
  have herr : (∫ χ, ‖w χ - p χ‖ ∂ρ) < ε := by
    refine lt_of_eq_of_lt (integral_congr_ae ?_) he
    filter_upwards [Lp.coeFn_sub (hw.toL1 w) (ContinuousMap.toLp 1 ρ ℂ p),
      hw.coeFn_toL1, ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) ρ p] with χ hχ h₁ h₂
    rw [hχ, Pi.sub_apply, h₁, h₂]
  unfold ρ at herr
  rw [integral_map (f := fun χ => ‖w χ - p χ‖) hS.aemeasurable (hmeas.sub p.continuous.measurable).norm.aestronglyMeasurable]
    at herr
  unfold ν at herr
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hf.norm.aemeasurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)] at herr
  have hi' : Integrable (fun x => f x * w (S x)) μ :=
    hf.mul_bdd (hmeas.comp hS).aestronglyMeasurable (c := 1)
      (.of_forall fun x => by by_cases hx : S x ∈ s <;> simp [w, hx])
  rw [← sub_zero (∫ x, f x * w (S x) ∂μ), ← hpz p hp, ← integral_sub hi' (hi p)]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) (lt_of_eq_of_lt
    (integral_congr_ae ?_) herr)
  exact .of_forall fun x => by
    dsimp only
    rw [← mul_sub, norm_mul, ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul]

end IET.Strip
