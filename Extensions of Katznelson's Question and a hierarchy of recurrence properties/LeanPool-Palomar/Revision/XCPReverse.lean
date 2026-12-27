module
public import Revision.UProcess
public import Katznelson.Banach

/-! Reverse transfer by a bounded-convergence argument on any conull set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper
open scoped ENNReal BoundedContinuousFunction

theorem visits {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (f : ℕ → X → ℝ) (hf : ∀ n, Integrable (f n) μ)
    (hb : ∀ n x, 0 ≤ f n x ∧ f n x ≤ 1) {d : ℝ} (hd : 0 < d)
    (hm : ∀ n, ∫ x, f n x ∂μ = d)
    {p : X → Prop} (he : ∀ᵐ x ∂μ, p x) :
    ∃ x, p x ∧ ∀ N, ∃ n ≥ N, d/2 ≤ f n x := by
  by_contra! h
  let g (n : ℕ) (x : X) := max (f n x - d/2) 0
  have hi (n : ℕ) : Integrable (g n) μ :=
    ((hf n).sub (integrable_const _)).sup (integrable_const _)
  have ht : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hi n).aestronglyMeasurable) (integrable_const _)
    · intro n
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [(hb n x).2]) zero_le_one
    filter_upwards [he] with x hx
    obtain ⟨m,hm⟩ := h x hx
    apply EventuallyEq.tendsto
    filter_upwards [eventually_ge_atTop m] with n hn
    exact max_eq_right (sub_nonpos.mpr (hm n hn).le)
  rw [integral_zero] at ht
  have hu : d/2 ≤ 0 := by
    apply ge_of_tendsto' ht
    intro n
    have hh := integral_mono ((hf n).sub (integrable_const (d/2))) (hi n)
      (fun _ => le_max_left _ _)
    simp only [Pi.sub_apply] at hh
    rw [integral_sub (hf n) (integrable_const _),hm,integral_const] at hh
    simp only [probReal_univ,one_smul] at hh
    linarith
  linarith

end Katznelson.Correspondence
end
