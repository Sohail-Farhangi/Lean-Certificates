module

public import IET.MassAC

/-! # Simultaneous weak limits for complex matrix entries -/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] [T2Space X] [CompactSpace X]

theorem exists_ac_real (u : Ultrafilter ℕ) {f : ℕ → X → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (f n) μ) (hb : ∀ n, (∫ x, ‖f n x‖ ∂μ) ≤ C) :
    ∃ j : X → ℂ, AC μ u (fun n x => f n x) j := by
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
  refine ⟨_, ((hd.ac hG hq).sub (hc.ac hF hp)).congr ?_ .rfl⟩
  intro n
  exact .of_forall fun x => by simp [G]

theorem exists_ac (u : Ultrafilter ℕ) {f : ℕ → X → ℂ} {C : ℝ}
    (hi : ∀ n, Integrable (f n) μ) (hb : ∀ n, (∫ x, ‖f n x‖ ∂μ) ≤ C) :
    ∃ j : X → ℂ, AC μ u f j := by
  have hr (n : ℕ) : Integrable (fun x => (f n x).re) μ := (hi n).re
  have him (n : ℕ) : Integrable (fun x => (f n x).im) μ := (hi n).im
  obtain ⟨j, hj⟩ := exists_ac_real u hr (fun n => (integral_mono (hr n).norm (hi n).norm
    (fun x => Complex.abs_re_le_norm (f n x))).trans (hb n))
  obtain ⟨k, hk⟩ := exists_ac_real u him (fun n => (integral_mono (him n).norm (hi n).norm
    (fun x => Complex.abs_im_le_norm (f n x))).trans (hb n))
  refine ⟨_, (hj.add (hk.mul (BoundedContinuousFunction.const X Complex.I))).congr ?_ .rfl⟩
  intro n
  exact .of_forall fun x => by
    change ((f n x).re : ℂ) + Complex.I * (f n x).im = f n x
    rw [mul_comm, Complex.re_add_im]

end IET.Mass
end
