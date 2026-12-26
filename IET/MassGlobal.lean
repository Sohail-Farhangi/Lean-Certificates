module

public import IET.Mass

/-! # Integrating the statewise mass estimate

The local bound works at every time. Its pointwise infimum therefore
provides the measurable minorant needed for the global estimate. This
avoids all questions about measurably choosing adjoint preimages.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Uniform lower bounds in each state integrate to a uniform lower bound.
The constants in the hypothesis are existentially quantified inside the
almost-everywhere statement and need not be given by a measurable function. -/
theorem global_lower [NeZero μ] {g : ℕ → X → ℝ}
    (hi : ∀ n, Integrable (g n) μ)
    (hp : ∀ᵐ x ∂μ, ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ g n x) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ∫ x, g n x ∂μ := by
  let r (x : X) := ⨅ n, g n x
  have hr : ∀ᵐ x ∂μ, 0 < r x := by
    filter_upwards [hp] with x hx
    obtain ⟨a, ha, hl⟩ := hx
    exact ha.trans_le (le_ciInf hl)
  have hrn (n : ℕ) : ∀ᵐ x ∂μ, r x ≤ g n x := by
    filter_upwards [hp] with x hx
    obtain ⟨a, _, hl⟩ := hx
    exact ciInf_le ⟨a, forall_mem_range.mpr hl⟩ n
  have hm : AEMeasurable r μ := .iInf (fun n => (hi n).aemeasurable)
  have hri : Integrable r μ := by
    apply (hi 0).mono' hm.aestronglyMeasurable
    filter_upwards [hr, hrn 0] with x hx hl
    exact (Real.norm_of_nonneg hx.le).trans_le hl
  have hnn : 0 ≤ᵐ[μ] r := hr.mono fun _ h => h.le
  refine ⟨∫ x, r x ∂μ, ?_, fun n => integral_mono_ae hri (hi n) (hrn n)⟩
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun hz => ?_
  obtain ⟨x, hx, h⟩ := (hr.and ((integral_eq_zero_iff_of_nonneg_ae hnn hri).mp hz.symm)).exists
  exact hx.ne' h

/-- An upper second moment bound makes the real-valued liminf meaningful. -/
theorem liminf_pos [IsProbabilityMeasure μ] {f : ℕ → X → ℝ} {d : ℝ}
    (hi : ∀ n, Integrable (f n) μ) (hs : ∀ n, Integrable (fun x => f n x ^ 2) μ)
    (hb : ∀ n, (∫ x, f n x ^ 2 ∂μ) ≤ d)
    (h : ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ∫ x, f n x ∂μ) :
    0 < liminf (fun n => ∫ x, f n x ∂μ) atTop := by
  obtain ⟨a, ha, hl⟩ := h
  apply ha.trans_le
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le _ (x := 1 + d) ?_)
    (Eventually.of_forall hl)
  intro n
  have he : (∫ x, f n x ∂μ) ≤ ∫ x, 1 + f n x ^ 2 ∂μ := by
    apply integral_mono (hi n) ((integrable_const _).add (hs n))
    intro x
    change f n x ≤ 1 + f n x ^ 2
    nlinarith [sq_nonneg (1 - f n x)]
  rw [integral_add (integrable_const _) (hs n), integral_const] at he
  simpa using he.trans (add_le_add_right (hb n) _)

/-- Statewise normalized prefix estimates imply the global first moment
bound. The phase measures may depend on the state. -/
theorem phase_lower {Y ι : Type*} [MeasurableSpace Y] [Fintype ι]
    [NeZero μ] (ν : X → Measure Y) [∀ x, IsFiniteMeasure (ν x)]
    (B : X → ℕ → Y → Matrix ι ι ℂ) {b : X → ℕ → ℝ}
    {w : X → ℕ → ι → ℝ} {v : X → ι → ℝ}
    (hb : ∀ x n, 0 < b x n) (hv : ∀ x i, 0 < v x i)
    (hw : ∀ x, ∃ δ : ℝ, 0 < δ ∧ ∀ n i j, δ * v x i ≤ w x n j)
    (hpre : ∀ᵐ x ∂μ, ∃ (C : ℝ) (k : ι → Lp ℂ 2 (ν x)) (kn : ℕ → ι → Lp ℂ 2 (ν x)),
      (∃ i, k i ≠ 0) ∧
      (∀ n, ∀ᵐ y ∂ν x, ∀ i, k i y = ∑ j, conj (B x n y j i) * kn n j y) ∧
      (∀ n, b x n * ∑ j, ‖kn n j‖ ^ 2 ≤ C))
    (hi : ∀ x n, Integrable (fun y => size (B x n y) (w x n) (v x) (b x n)) (ν x))
    (hg : ∀ n, Integrable (fun x => ∫ y, size (B x n y) (w x n) (v x) (b x n) ∂ν x) μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ∫ x, ∫ y, size (B x n y) (w x n) (v x) (b x n) ∂ν x ∂μ := by
  apply global_lower hg
  filter_upwards [hpre] with x hx
  obtain ⟨C, k, kn, hk, he, hkn⟩ := hx
  obtain ⟨δ, hδ, hδw⟩ := hw x
  exact adjoint_lower (B x) k kn (hb x) (hv x) hδ hδw hk he hkn (hi x)

end IET.Mass
end
