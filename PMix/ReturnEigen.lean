module

public import PMix.TileReturn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Support

/-! # A partially rigid sequence returns every eigenvalue to one -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PMix
variable {T : ℝ → ℝ} {f : ℝ → ℂ} {z : ℂ} {q : ℕ → ℕ} {c : ℝ}

def EigenFunction (T : ℝ → ℝ) (z : ℂ) (f : ℝ → ℂ) :=
  Measurable f ∧ ¬ f =ᵐ[μ] (fun _ ↦ 0) ∧ ∀ᵐ x ∂μ, f (T x) = z * f x

theorem EigenFunction.iterate (h : EigenFunction T z f) (ht : MeasurePreserving T μ μ)
    (n : ℕ) : ∀ᵐ x ∂μ, f (T^[n] x) = z^n * f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih,(ht.iterate n).quasiMeasurePreserving.ae h.2.2] with x hx hx'
    rw [Function.iterate_succ_apply',hx',hx,pow_succ',mul_assoc]

theorem EigenFunction.support (h : EigenFunction T z f) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ δ : ℝ, 0 < δ → 0 < μ.real (f ⁻¹' ball u δ) := by
  have he : ∀ᵐ x ∂μ, f x ∈ (μ.map f).support :=
    ae_of_ae_map h.1.aemeasurable Measure.support_mem_ae
  obtain ⟨x,hx,hz⟩ : ∃ x, f x ∈ (μ.map f).support ∧ f x ≠ 0 := by
    by_contra! hc
    exact h.2.1 (he.mono hc)
  refine ⟨f x,hz,?_⟩
  intro δ hδ
  have hp := (Measure.mem_support_iff_forall _).mp hx _ (ball_mem_nhds _ hδ)
  rw [Measure.map_apply h.1 measurableSet_ball] at hp
  exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)


theorem UniformReturn.eigen (h : UniformReturn T q c) (hc : 0 < c)
    (ht : MeasurePreserving T μ μ) (hf : EigenFunction T z f) :
    Tendsto (fun j ↦ z^(q j)) atTop (𝓝 1) := by
  obtain ⟨u,hu,hs⟩ := hf.support
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hdiv : ContinuousAt (fun p : ℂ × ℂ ↦ p.2 / p.1) (u,u) :=
    continuous_snd.continuousAt.div continuous_fst.continuousAt hu
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hdiv ε hε
  let r := min δ ‖u‖
  have hr : 0 < r := lt_min hδ (norm_pos_iff.mpr hu)
  let S := f ⁻¹' ball u r
  have he := (mul_pos hc (hs r hr)).trans_le (h S (measurableSet_ball.preimage hf.1))
  filter_upwards [eventually_lt_of_lt_liminf he
    (isBoundedUnder_of_eventually_ge (a := (0:ℝ))
      (Eventually.of_forall fun _ ↦ corr_nonneg ..))] with j hj
  have hμ : μ (S ∩ T^[q j] ⁻¹' S) ≠ 0 := fun he' ↦
    hj.ne' ((measureReal_eq_zero_iff (measure_ne_top μ _)).mpr he')
  obtain ⟨x,⟨hx,hy⟩,hxy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμ
    (ae_restrict_of_ae (hf.iterate ht (q j)))
  have h₁ : dist (f x) u < r := hx
  have h₂ : dist (f (T^[q j] x)) u < r := hy
  have hn : f x ≠ 0 := by
    intro hn
    rw [hn,dist_zero_left] at h₁
    exact h₁.not_ge (min_le_right _ _)
  have hh := hd (x := (f x,f (T^[q j] x))) (by
    rw [Prod.dist_eq]
    exact max_lt (h₁.trans_le (min_le_left _ _)) (h₂.trans_le (min_le_left _ _)))
  simpa only [hxy,mul_div_cancel_right₀ _ hn,div_self hu] using hh

end PMix
