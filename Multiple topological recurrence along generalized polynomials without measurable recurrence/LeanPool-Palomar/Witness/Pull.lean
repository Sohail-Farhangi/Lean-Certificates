module
public import Witness.Cylinder
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Strong convergence of Koopman operators from eventually exact
pointwise convergence of every observation. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {J : X → X}

theorem pull_twice (hm : MeasurePreserving J μ μ) (hi : Function.Involutive J)
    (f : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving J hm (Lp.compMeasurePreserving J hm f) = f := by
  apply Lp.ext
  have h := Lp.coeFn_compMeasurePreserving f hm
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving J hm f) hm, hm.quasiMeasurePreserving.ae_eq_comp h]
      with x hx hy
  exact hx.trans (hy.trans (congrArg f (hi x)))

def pull (hm : MeasurePreserving J μ μ) (hi : Function.Involutive J) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  __ := Lp.compMeasurePreservingₗᵢ ℂ J hm
  invFun := Lp.compMeasurePreserving J hm
  left_inv := pull_twice hm hi
  right_inv := pull_twice hm hi

theorem pull_involutive (hm : MeasurePreserving J μ μ) (hi : Function.Involutive J) :
    Function.Involutive (pull hm hi) := pull_twice hm hi

theorem pull_ae (hm : MeasurePreserving J μ μ) (hi : Function.Involutive J)
    (f : Lp ℂ 2 μ) : ⇑(pull hm hi f) =ᵐ[μ] ⇑f ∘ J :=
  Lp.coeFn_compMeasurePreserving f hm

theorem koop_ae (T : Dyn X) (g : ZZ) (f : Lp ℂ 2 T.measure) :
    ⇑(T.koopmanRep g f) =ᵐ[T.measure] ⇑f ∘ T.act g :=
  Lp.coeFn_compMeasurePreserving f (T.preserves g)

theorem norm_integral (f : Lp ℂ 2 μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  simp_rw [← real_inner_self_eq_norm_sq,L2.inner_def]

instance via_countable (S : Set ℕ) : (via S).IsCountablyGenerated := by
  unfold via
  infer_instance

theorem bounded_tendsto [IsFiniteMeasure μ] {S : Set ℕ} {f : ℕ → Lp ℂ 2 μ} {g : Lp ℂ 2 μ}
    (M : ℝ) (hb : ∀ᶠ n in via S, ∀ᵐ x ∂μ, ‖f n x - g x‖ ≤ M)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) (via S) (𝓝 (g x))) :
    Tendsto f (via S) (𝓝 g) := by
  have ht : Tendsto (fun n => ∫ x, ‖f n x - g x‖^2 ∂μ) (via S)
      (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M^2)
    · exact .of_forall fun n =>
        ((Lp.aestronglyMeasurable (f n)).sub (Lp.aestronglyMeasurable g)).norm.pow 2
    · filter_upwards [hb] with n hn
      filter_upwards [hn] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    · exact integrable_const _
    · filter_upwards [h] with x hx
      simpa using ((hx.sub_const (g x)).norm.pow 2)
  rw [integral_zero] at ht
  have h1 : Tendsto (fun n => ‖f n - g‖^2) (via S) (𝓝 0) := by
    apply ht.congr'
    refine .of_forall fun n => ?_
    dsimp only
    rw [norm_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (f n) g] with x hx
    rw [hx]; rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h1.sqrt

end Witness
