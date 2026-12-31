module

public import PMix.PrefixDrift
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Positive drift from two estimates in probability

A successful phase test need only have probability three quarters.
The possible loss on the remainder depends on the same q as the
gain, thanks to the inverse estimate. No integrability of logarithms
of distances to hyperplanes is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace PMix.Window
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem lower_on_probability {f : X → ℝ} (hf : Integrable f μ)
    {a b : ℝ} (ha : ∀ᵐ x ∂μ, a ≤ f x)
    {s : Set X} (hs : MeasurableSet s) (hp : 3/4 ≤ μ.real s)
    (hb : ∀ x ∈ s, b ≤ f x) :
    (3*b+a)/4 ≤ ∫ x, f x ∂μ := by
  rcases le_total b a with h|h
  · have he := integral_mono_ae (integrable_const _) hf ha
    simp only [integral_const,probReal_univ,one_smul] at he
    linarith
  · have hi : Integrable (s.indicator fun _ ↦ b-a) μ :=
      (integrable_const _).indicator hs
    have hl : (fun x ↦ a + s.indicator (fun _ ↦ b-a) x) ≤ᵐ[μ] f := by
      filter_upwards [ha] with x hx
      by_cases ht : x ∈ s
      · rw [Set.indicator_of_mem ht]
        linarith only [hb x ht]
      · simpa only [Set.indicator_of_notMem ht,add_zero] using hx
    have he := integral_mono_ae ((integrable_const _).add hi) hf hl
    simp only [Pi.add_apply] at he
    rw [integral_add (integrable_const _) hi,integral_indicator hs,
      setIntegral_const,integral_const,probReal_univ,one_smul,smul_eq_mul] at he
    linarith only [he,mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h)]

theorem log_mean {f : X → ℝ} (hf : Integrable (fun x ↦ Real.log (f x)) μ)
    (hf' : ∀ x, 0 < f x)
    {q C ε : ℝ} (hC : 0 < C) (hq : 0 < q) (hε : 0 < ε)
    (ha : ∀ᵐ x ∂μ, 1 ≤ C * f x * q)
    {s : Set X} (hs : MeasurableSet s) (hp : 3/4 ≤ μ.real s)
    (hb : ∀ x ∈ s, ε*q ≤ f x) :
    let G := (∫ x, Real.log (f x) ∂μ);
    -Real.log C - Real.log q ≤ G ∧
    (2*Real.log q + 3*Real.log ε - Real.log C)/4 ≤ G := by
  have hl : ∀ᵐ x ∂μ, -Real.log C - Real.log q ≤ Real.log (f x) := by
    filter_upwards [ha] with x hx
    have hi := Real.log_nonneg hx
    rw [Real.log_mul (mul_pos hC (hf' x)).ne' hq.ne',
      Real.log_mul hC.ne' (hf' x).ne'] at hi
    linarith
  constructor
  · simpa using integral_mono_ae (integrable_const _) hf hl
  · have he := lower_on_probability hf hl hs hp
      (fun x hx ↦ Real.log_le_log (mul_pos hε hq) (hb x hx))
    rw [Real.log_mul hε.ne' hq.ne'] at he
    linarith only [he]

end PMix.Window
