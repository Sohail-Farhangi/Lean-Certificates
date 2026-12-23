module
public import Witness.Schedule
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The skew function is the real part of an entire function on
the real axis. Uniform bounds are required only eventually on each
fixed disk. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

theorem summable_majorant (D : ℕ → ℂ → ℂ) (hd : ∀ j, Differentiable ℂ (D j))
    {e : ℕ → ℝ} (he : Summable e) (hb : ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ (j:ℝ)+1 → ‖D j z‖ ≤ e j)
    (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ i z, ‖z‖ ≤ R → ‖D i z‖ ≤ u i := by
  choose b hb' using fun j => (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    (hd j).continuous.continuousOn
  refine ⟨fun j => if R ≤ (j:ℝ)+1 then e j else b j,he.congr_atTop ?_,?_⟩
  · obtain ⟨n,hn⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop n] with j hj
    rw [ite_eq_left (show R ≤ (j:ℝ)+1 by linarith [Nat.cast_le (α := ℝ) |>.mpr hj])]
  · intro i z hz
    dsimp only
    split
    · exact hb _ _ (hz.trans ‹_›)
    · exact hb' i z (by rwa [mem_closedBall,dist_zero_right])

theorem entire_series (D : ℕ → ℂ → ℂ) (hd : ∀ j, Differentiable ℂ (D j))
    {e : ℕ → ℝ} (he : Summable e) (hb : ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ (j:ℝ)+1 → ‖D j z‖ ≤ e j) :
    Differentiable ℂ (fun z => ∑' j, D j z) ∧ ∀ z : ℂ, Summable (fun i => D i z) := by
  constructor
  · intro z
    obtain ⟨u,hu,hu'⟩ := summable_majorant D hd he hb (‖z‖+1)
    have hh := Complex.differentiableOn_tsum_of_summable_norm hu
      (fun j => (hd j).differentiableOn) (isOpen_ball (x := (0:ℂ)) (ε := ‖z‖+1))
      (fun j x hx => hu' j x (by rw [mem_ball,dist_zero_right] at hx; exact hx.le))
    exact hh.differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball,dist_zero_right]; linarith))
  · intro z
    obtain ⟨u,hu,hu'⟩ := summable_majorant D hd he hb ‖z‖
    exact Summable.of_norm_bounded hu fun i => hu' _ _ le_rfl

theorem real_analytic {D : ℂ → ℂ} (hD : Differentiable ℂ D) (t : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => (D x).re) t := by
  have ha : AnalyticAt ℝ D (t:ℂ) := (hD.analyticAt _).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (ha.comp (Complex.ofRealCLM.analyticAt t))
end Witness.Torus
