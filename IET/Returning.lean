module

public import IET.Rajchman
public import IET.BoundaryMatrix

/-! # Returning Fourier coefficients and the time lattice

The vectors at the terminal endpoint need not converge pointwise.
Convergence in L¹ suffices, even for the moving Fourier index.
-/

@[expose] public section
open Filter MeasureTheory Set Mixing
open scoped Topology Mixing

namespace IET.Boundary

variable {Γ : Type*} [AddCommGroup Γ]

/-- The affine pullback sends a nonzero fixed source index to indices
escaping every finite set of the marked terminal lattice. -/
theorem escape {r : Γ →+ ℝ} (hr : Function.Injective r)
    {t : ℕ → Γ →+ ℝ} (ht : ∀ v, Tendsto (fun n => t n v) atTop (𝓝 (r v)))
    {u : ℕ → Γ} (hu : ∀ n, u n ≠ 0)
    (hz : Tendsto (fun n => t n (u n)) atTop (𝓝 0)) : Tendsto u atTop cofinite := by
  intro s hs
  have hs' : (sᶜ : Set Γ).Finite := hs
  have hne (v : Γ) : ∀ᶠ n in atTop, u n ≠ v := by
    by_cases hv : v = 0
    · exact .of_forall fun n => fun e => hu n (e.trans hv)
    have hrv : 0 ≠ r v := fun e => hv (hr (e.symm.trans (map_zero r).symm))
    have he := (hz.sub (ht v)).eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hrv))
    filter_upwards [he] with n hn
    replace hn := sub_ne_zero.mp hn
    exact fun e => hn (congrArg (t n) e)
  have he := (eventually_all_finite hs').mpr (fun v _ => hne v)
  change ∀ᶠ n in atTop, u n ∈ s
  filter_upwards [he] with n hn
  exact not_not.mp fun h => hn (u n) h rfl

variable [Countable Γ] {μ : Measure (Phase Γ)} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

theorem fibre_riemann_lebesgue {r : Γ →+ ℝ} (hr : Function.Injective r)
    {f : Phase Γ → ℂ} (hf : Integrable f μ) :
    Tendsto (coefficient μ f) cofinite (𝓝 0) := by
  classical
  let _ : Countable (Multiplicative Γ) := Multiplicative.ofAdd.surjective.countable
  have hμ : Rajchman μ := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cofinite_ne (1 : Multiplicative Γ)] with g hg
    have hg' : -g.toAdd ≠ 0 := fun e => hg (Multiplicative.toAdd.injective (neg_eq_zero.mp e))
    have he := scalar_coefficient μ r hr (-g.toAdd) 1
    simp only [coefficient, neg_neg, one_mul, hg', ite_false, wave] at he
    exact he.symm
  have hi : Function.Injective (fun v : Γ => Multiplicative.ofAdd (-v)) :=
    Multiplicative.ofAdd.injective.comp neg_injective
  exact (hμ.weight f hf).comp hi.tendsto_cofinite

omit [Countable Γ] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
theorem coefficient_variation {f g : Phase Γ → ℂ} (hf : Integrable f μ)
    (hg : Integrable g μ) (u : Γ) :
    ‖coefficient μ f u - coefficient μ g u‖ ≤ ∫ χ, ‖f χ - g χ‖ ∂μ := by
  rw [coefficient, coefficient, ← integral_sub (integrable_test hf _) (integrable_test hg _)]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  exact .of_forall fun χ => by
    dsimp only
    rw [← sub_mul, norm_mul, show ‖wave (-u) χ‖ = 1 from
      Circle.norm_coe (dualEvaluation (Multiplicative.ofAdd (-u)) χ), mul_one]

theorem returning_coefficient {r : Γ →+ ℝ} (hr : Function.Injective r)
    {f : Phase Γ → ℂ} {F : ℕ → Phase Γ → ℂ}
    (hf : Integrable f μ) (hF : ∀ n, Integrable (F n) μ)
    (hret : Tendsto (fun n => ∫ χ, ‖F n χ - f χ‖ ∂μ) atTop (𝓝 0))
    {u : ℕ → Γ} (hu : Tendsto u atTop cofinite)
    {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ = 1) :
    Tendsto (fun n => w n * coefficient μ (F n) (u n)) atTop (𝓝 0) := by
  have hm := (fibre_riemann_lebesgue hr hf).comp hu
  rw [tendsto_zero_iff_norm_tendsto_zero] at hm ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (show Tendsto
    (fun n => (∫ χ, ‖F n χ - f χ‖ ∂μ) + ‖coefficient μ f (u n)‖) atTop (𝓝 0) by
      have hsum := hret.add hm
      rw [add_zero] at hsum
      exact hsum)
  intro n
  rw [norm_mul, hw, one_mul]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add_left (coefficient_variation (hF n) hf (u n)) _)

end IET.Boundary
