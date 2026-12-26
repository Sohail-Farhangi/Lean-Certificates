module

public import IET.MassCombined

/-! # Localization of weak limits by measurable cells in the base

In time-lattice coordinates the chart changes are only countably
piecewise continuous. For output Gram matrices, however, all fibre
L¹ norms are bounded by the number of letters. Thus we can insert
arbitrary measurable base cutoffs in a weak limit. This argument
uses no regularity of the boundaries of the cells.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [TopologicalSpace Z] [TopologicalSpace X] [BorelSpace Z] [BorelSpace (Z × X)]
  [TopologicalSpace.MetrizableSpace Z] {η : Measure Z} {m : Measure X}
  {ρ : Measure (Z × X)} [IsFiniteMeasure η] [IsFiniteMeasure m]
  {l : Filter ℕ} {g : ℕ → Z × X → ℂ} {j : Z × X → ℂ} {d : ℝ}

def mask (s : Set Z) (f : Z × X → ℂ) :=
  (Prod.fst ⁻¹' s : Set (Z × X)).indicator f

omit [MeasurableSpace Z] [MeasurableSpace X] [TopologicalSpace Z] [TopologicalSpace X]
  [BorelSpace Z] [BorelSpace (Z × X)] [TopologicalSpace.MetrizableSpace Z] in
theorem mask_apply (s : Set Z) (f : Z × X → ℂ) (p : Z × X) :
    mask s f p = s.indicator (fun _ => (1:ℂ)) p.1 * f p := by
  by_cases h : p.1 ∈ s <;> simp [mask, h]

theorem Control.mask (hc : Control (η.prod m) l g ρ j)
    (hb : ∀ n, ∀ᵐ z ∂η, (∫ x, ‖g n (z,x)‖ ∂m) ≤ d)
    {s : Set Z} (hs : MeasurableSet s) :
    Control (η.prod m) l (fun n => Mass.mask s (g n)) ρ (Mass.mask s j) := by
  have hs' : MeasurableSet (Prod.fst ⁻¹' s : Set (Z × X)) := measurable_fst hs
  refine ⟨fun n => (hc.term n).indicator hs',hc.density.indicator hs',fun φ => ?_⟩
  let w := s.indicator (fun _ => (1:ℂ))
  let F (n : ℕ) (z : Z) := ∫ x, φ (z,x) * g n (z,x) ∂m
  let ν := ofDensity (integrable_mul_test hc.density φ).norm (.of_forall fun _ => norm_nonneg _)
  let κ := (ν : Measure (Z × X)).fst
  have hF' (n : ℕ) : ∀ᵐ z ∂η, ‖F n z‖ ≤ ‖φ‖ * d := by
    filter_upwards [hb n, (hc.term n).prod_right_ae] with z hz hi
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.norm.const_mul _)
    exact .of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm _) (norm_nonneg _)
  have hw : Integrable w (η + κ) := (integrable_const _).indicator hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (3 * (|‖φ‖ * d| + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ψ, hp, hi⟩ := hw.exists_boundedContinuous_integral_sub_le hδ
  have hd : Integrable (fun x => ‖w x - ψ x‖) (η + κ) := (hw.sub hi).norm
  rw [integral_add_measure hd.left_of_add_measure hd.right_of_add_measure] at hp
  have he : 0 ≤ ∫ x, ‖w x - ψ x‖ ∂η := integral_nonneg fun _ => norm_nonneg _
  have hk : 0 ≤ ∫ x, ‖w x - ψ x‖ ∂κ := integral_nonneg fun _ => norm_nonneg _
  let Ψ : Z × X →ᵇ ℂ := ψ.compContinuous ⟨Prod.fst, continuous_fst⟩ * φ
  have he' (f : Z × X → ℂ) (μ : Measure (Z × X)) (hf : Integrable f μ) :
      (∫ p, φ p * Mass.mask s f p ∂μ) - (∫ p, Ψ p * f p ∂μ) =
        ∫ p, (w p.1 - ψ p.1) * (φ p * f p) ∂μ := by
    erw [← integral_sub (integrable_mul_test (hf.indicator hs') φ) (integrable_mul_test hf Ψ)]
    apply integral_congr_ae
    refine .of_forall fun p => ?_
    change φ p * Mass.mask s f p - ψ p.1 * φ p * f p = _
    rw [mask_apply]
    unfold w
    ring
  have hi' (f : Z × X → ℂ) (μ : Measure (Z × X)) (hf : Integrable f μ) :
      Integrable (fun p => (w p.1 - ψ p.1) * (φ p * f p)) μ := by
    apply ((integrable_mul_test (hf.indicator hs') φ).sub (integrable_mul_test hf Ψ)).congr
    refine .of_forall fun p => ?_
    change φ p * Mass.mask s f p - ψ p.1 * φ p * f p = _
    rw [mask_apply]
    unfold w
    ring
  have h₁ (n : ℕ) : dist (∫ p, φ p * Mass.mask s (g n) p ∂η.prod m)
      (∫ p, Ψ p * g n p ∂η.prod m) ≤ δ * |‖φ‖ * d| := by
    rw [dist_eq_norm, he' _ _ (hc.term n), integral_prod _ (hi' _ _ (hc.term n))]
    simp_rw [integral_const_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show
      (∫ x, ‖w x - ψ x‖ ∂η) ≤ δ by linarith) (abs_nonneg _))
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hd.left_of_add_measure.mul_const _)
    filter_upwards [hF' n] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hz.trans (le_abs_self _)) (norm_nonneg _)
  have h₂ : dist (∫ p, φ p * Mass.mask s j p ∂ρ) (∫ p, Ψ p * j p ∂ρ) ≤ δ := by
    rw [dist_eq_norm, he' _ _ hc.density]
    refine (norm_integral_le_integral_norm _).trans ?_
    suffices h : (∫ p, ‖(w p.1 - ψ p.1) * (φ p * j p)‖ ∂ρ) =
        (∫ z, ‖w z - ψ z‖ ∂κ) by rw [h]; linarith
    unfold κ Measure.fst
    rw [integral_map measurable_fst.aemeasurable hd.right_of_add_measure.aestronglyMeasurable]
    unfold ν
    erw [ofDensity_integral]
    simp only [norm_mul]
  filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto Ψ) δ hδ] with n hn

  have ha : δ * |‖φ‖ * d| + (δ + δ) ≤ ε := by
    have hδ' : δ * (3 * (|‖φ‖ * d| + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg hδ.le (abs_nonneg (‖φ‖ * d))]
  have ht := (dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le hn
    ((dist_comm _ _).trans_le h₂))
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt (h₁ n) ht).trans_le ha)

end IET.Mass
end
