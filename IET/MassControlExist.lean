module

public import IET.MassControl

/-! # Full control-measure representations for complex matrix entries -/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  {μ : Measure X} [T2Space X] [CompactSpace X]

theorem exists_control_real (u : Ultrafilter ℕ) {f : ℕ → X → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (f n) μ) (hb : ∀ n, (∫ x, ‖f n x‖ ∂μ) ≤ C) :
    ∃ (ρ : FiniteMeasure X) (j : X → ℂ), Control μ u (fun n x => f n x) ρ j := by
  let F (n : ℕ) (x : X) := ‖f n x‖
  let G (n : ℕ) (x : X) := F n x + f n x
  have hF (n : ℕ) : Integrable (F n) μ := (hi n).norm
  have hG (n : ℕ) : Integrable (G n) μ := (hF n).add (hi n)
  have hp (n : ℕ) : 0 ≤ᵐ[μ] F n := .of_forall fun _ => norm_nonneg _
  have hq (n : ℕ) : 0 ≤ᵐ[μ] G n := .of_forall fun x =>
    neg_le_iff_add_nonneg.mp (neg_le_abs (f n x))
  have hG' (n : ℕ) : (∫ x, G n x ∂μ) ≤ C + C := by
    unfold G
    rw [integral_add (hF n) (hi n)]
    exact add_le_add (hb n) ((integral_mono (hi n) (hF n) (fun x => le_abs_self (f n x))).trans (hb n))
  obtain ⟨ν, _, hc⟩ := compact_limit u hF hp hb
  obtain ⟨ρ, _, hd⟩ := compact_limit u hG hq hG'
  let σ : Measure X := (ν : Measure X) + (ρ : Measure X)
  have hν : (ν : Measure X) ≤ σ := Measure.le_add_right le_rfl
  have hρ : (ρ : Measure X) ≤ σ := Measure.le_add_left le_rfl
  have h₁ := (hc.control hF hp).upgrade hν
  have h₂ := (hd.control hG hq).upgrade hρ
  refine ⟨⟨σ, inferInstance⟩, _, (h₂.add (h₁.mul (-1))).congr ?_⟩
  intro n x
  simp [G]

theorem exists_control (u : Ultrafilter ℕ) {f : ℕ → X → ℂ} {C : ℝ}
    (hi : ∀ n, Integrable (f n) μ) (hb : ∀ n, (∫ x, ‖f n x‖ ∂μ) ≤ C) :
    ∃ (ρ : FiniteMeasure X) (j : X → ℂ), Control μ u f ρ j := by
  have hr (n : ℕ) : Integrable (fun x => (f n x).re) μ := (hi n).re
  have him (n : ℕ) : Integrable (fun x => (f n x).im) μ := (hi n).im
  obtain ⟨ρ, j, hj⟩ := exists_control_real u hr (fun n => (integral_mono (hr n).norm (hi n).norm
    (fun x => Complex.abs_re_le_norm (f n x))).trans (hb n))
  obtain ⟨ν, k, hk⟩ := exists_control_real u him (fun n => (integral_mono (him n).norm (hi n).norm
    (fun x => Complex.abs_im_le_norm (f n x))).trans (hb n))
  let σ : Measure X := (ρ : Measure X) + (ν : Measure X)
  have hρ : (ρ : Measure X) ≤ σ := Measure.le_add_right le_rfl
  have hν : (ν : Measure X) ≤ σ := Measure.le_add_left le_rfl
  refine ⟨⟨σ, inferInstance⟩, _, ((hj.upgrade hρ).add ((hk.upgrade hν).mul Complex.I)).congr ?_⟩
  intro n x
  rw [mul_comm, Complex.re_add_im]

end IET.Mass
end
