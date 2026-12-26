module

public import IET.LocalObservation
public import IET.Koopman
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Strong convergence of the tests on returning branches
-/

@[expose] public section
noncomputable section

namespace IET.Local

open Filter MeasureTheory Set IET.OneLetter
open scoped InnerProductSpace Topology ENNReal

variable {Y : Type*} [MeasurableSpace Y] {ω : Measure Y}

theorem l2_dominated {u : ℕ → Lp ℂ 2 ω} {v : Lp ℂ 2 ω} {b : Y → ℝ}
    (hb : Integrable (fun y => b y ^ 2) ω)
    (hu : ∀ n, ∀ᵐ y ∂ω, ‖u n y - v y‖ ≤ b y)
    (hv : ∀ᵐ y ∂ω, Tendsto (fun n => u n y) atTop (𝓝 (v y))) :
    Tendsto u atTop (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun n => ∫ y, ‖(u n - v) y‖ ^ 2 ∂ω) atTop
      (𝓝 (∫ _y, (0 : ℝ) ∂ω)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (Lp.aestronglyMeasurable _).norm.pow 2) hb ?_ ?_
    · intro n
      filter_upwards [hu n, Lp.coeFn_sub (u n) v] with y hy he
      rw [he, Pi.sub_apply, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hy 2
    · filter_upwards [hv, ae_all_iff.mpr (fun n => Lp.coeFn_sub (u n) v)] with y hy he
      simp_rw [he, Pi.sub_apply]
      simpa using ((hy.sub_const (v y)).norm.pow 2)
  simp_rw [IET.Mass.integral_sq] at h
  simpa using h.sqrt

/-- Eventual pointwise membership away from the limiting cuts suffices
for strong convergence of all restricted tests. -/
theorem strong_cut {A : ℕ → Set Y} {B : Set Y}
    (hA : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
    (h : ∀ᵐ y ∂ω, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B) (v : Lp ℂ 2 ω) :
    Tendsto (fun n => cut ω (hA n) v) atTop (𝓝 (cut ω hB v)) := by
  have he (n : ℕ) : cut ω (hA n) v =ᵐ[ω] (A n).indicator v := cutFn_ae (hA n) v
  have he' : cut ω hB v =ᵐ[ω] B.indicator v := cutFn_ae hB v
  apply l2_dominated (b := fun y => ‖v y‖) (Lp.memLp v).norm.integrable_sq
  · intro n
    filter_upwards [he n, he'] with y hy hy'
    by_cases ha : y ∈ A n <;> by_cases hb : y ∈ B <;> simp [hy, hy', ha, hb]
  · filter_upwards [h, ae_all_iff.mpr he, he'] with y hy ha hb
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hy] with n hn
    rw [hb, ha n]
    by_cases h' : y ∈ B <;> simp [hn, h']

variable [IsFiniteMeasure ω]

theorem strong_flag {A : ℕ → Set Y} {B : Set Y}
    (hA : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
    (h : ∀ᵐ y ∂ω, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B) :
    Tendsto (fun n => flag ω (hA n)) atTop (𝓝 (flag ω hB)) := by
  have he {D : Set Y} (hd : MeasurableSet D) :
      cut ω hd (flag ω MeasurableSet.univ) = flag ω hd := by
    apply Lp.ext
    filter_upwards [cutFn_ae hd (flag ω MeasurableSet.univ), flag_ae (μ := ω) hd,
      flag_ae (μ := ω) MeasurableSet.univ] with y h₁ h₂ h₃
    change cutFn hd (flag ω MeasurableSet.univ) y = _
    by_cases hm : y ∈ D <;> simp [h₁, h₂, h₃, hm]
  simpa only [he] using strong_cut hA hB h (flag ω MeasurableSet.univ)

theorem mass_limit {A : ℕ → Set Y} {B : Set Y}
    (hA : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
    (h : ∀ᵐ y ∂ω, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B) :
    Tendsto (fun n => ω.real (A n)) atTop (𝓝 (ω.real B)) := by
  simpa only [flag_energy] using (strong_flag hA hB h).norm.pow 2

variable [MetricSpace Y] [BorelSpace Y] [WeaklyLocallyCompactSpace Y] [ω.Regular]

/-- Pointwise convergence of the normalized return maps implies strong
Koopman convergence. No convergence of the inverses is needed. -/
theorem strong_pull {S : Y → Y} {R : ℕ → Y → Y}
    (hR : ∀ n, MeasurePreserving (R n) ω ω) (hS : MeasurePreserving S ω ω)
    (h : ∀ᵐ y ∂ω, Tendsto (fun n => R n y) atTop (𝓝 (S y))) (v : Lp ℂ 2 ω) :
    Tendsto (fun n => pull (hR n) v) atTop (𝓝 (pull hS v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨g, hg₁, hg₂, hg₃, hg₄⟩ := (Lp.memLp v).exists_hasCompactSupport_eLpNorm_sub_le
    (by simp) (ENNReal.ofReal_ne_zero_iff.mpr hε')
  let w := hg₄.toLp g
  have hw : w =ᵐ[ω] g := hg₄.coeFn_toLp
  have hdiff : ‖v - w‖ ≤ ε / 4 := by
    have he : ⇑(v - w) =ᵐ[ω] ⇑v - g :=
      (Lp.coeFn_sub v w).trans (EventuallyEq.rfl.sub hw)
    rw [Lp.norm_def, eLpNorm_congr_ae he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg₂).trans_eq (ENNReal.toReal_ofReal hε'.le)
  obtain ⟨M, hM⟩ := hg₁.exists_bound_of_continuous hg₃
  have he {f : Y → Y} (hf : MeasurePreserving f ω ω) : pull hf w =ᵐ[ω] g ∘ f :=
    (Lp.coeFn_compMeasurePreserving w hf).trans (hf.quasiMeasurePreserving.ae_eq_comp hw)
  have hlim : Tendsto (fun n => pull (hR n) w) atTop (𝓝 (pull hS w)) := by
    apply l2_dominated (b := fun _ => M + M) (integrable_const _)
    · intro n
      filter_upwards [he (hR n), he hS] with y h₁ h₂
      rw [h₁, h₂]
      exact (norm_sub_le _ _).trans (add_le_add (hM _) (hM _))
    · filter_upwards [h, ae_all_iff.mpr (fun n => he (hR n)), he hS] with y hy h₁ h₂
      simp_rw [h₁, h₂]
      exact (hg₃.tendsto _).comp hy
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε/4) hε'] with n hn
  have hd := dist_triangle4 (pull (hR n) v) (pull (hR n) w) (pull hS w) (pull hS v)
  rw [(pull (hR n)).isometry.dist_eq, (pull hS).isometry.dist_eq, dist_comm w, dist_eq_norm v] at hd
  exact hd.trans_lt (by linarith)

end IET.Local

end
