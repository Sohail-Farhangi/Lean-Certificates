module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# A positive Fourier cutoff on the additive circle

Use the Fourier series of an indicator to expand its correlation with
its translates. The coefficients of that correlation are nonnegative,
so dividing by the mass of the set gives a probability on the integers.
-/

@[expose] public section
noncomputable section

namespace IET.StripKernel

open MeasureTheory AddCircle
open scoped InnerProductSpace ComplexConjugate

abbrev CircleTime := AddCircle (1 : ℝ)
abbrev circleMeasure : Measure CircleTime := haarAddCircle

def translate (x : CircleTime) : Lp ℂ 2 circleMeasure →ₗᵢ[ℂ] Lp ℂ 2 circleMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ (x + ·) (measurePreserving_add_left circleMeasure x)

theorem translate_mode (x : CircleTime) (n : ℤ) :
    translate x (fourierLp 2 n) = fourier n x • fourierLp 2 n := by
  let h := measurePreserving_add_left circleMeasure x
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (fourierLp 2 n) h).trans ?_
  filter_upwards [h.quasiMeasurePreserving.ae_eq_comp (coeFn_fourierLp 2 n),
    coeFn_fourierLp (T := 1) 2 n, Lp.coeFn_smul (fourier n x) (fourierLp 2 n : Lp ℂ 2 circleMeasure)]
    with y hy hy' hs
  rw [hy, hs, Pi.smul_apply, hy', smul_eq_mul]
  simp only [Function.comp_apply, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- Positive Fourier expansion of a correlation of translates. -/
theorem translation_expansion (f : Lp ℂ 2 circleMeasure) (x : CircleTime) :
    HasSum (fun n : ℤ => (↑(‖fourierCoeff f n‖ ^ 2) : ℂ) * fourier n x)
      ⟪f, translate x f⟫_ℂ := by
  have hs := ((hasSum_fourier_series_L2 f).mapL (translate x).toContinuousLinearMap).mapL
    (innerSL ℂ f)
  refine hs.congr_fun fun n => ?_
  symm
  change ⟪f, translate x (fourierCoeff f n • fourierLp 2 n)⟫_ℂ = _
  rw [map_smul, translate_mode, inner_smul_right, inner_smul_right]
  have he : ⟪f, fourierLp 2 n⟫_ℂ = conj (fourierCoeff f n) := by
    rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis, inner_conj_symm]
  rw [he, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]

variable {s : Set CircleTime}

def ind (hs : MeasurableSet s) : Lp ℂ 2 circleMeasure :=
  indicatorConstLp 2 hs (measure_ne_top circleMeasure _) 1

theorem indicator_expansion (hs : MeasurableSet s) (x : CircleTime) :
    HasSum (fun n : ℤ => (↑(‖fourierCoeff (ind hs) n‖ ^ 2) : ℂ) * fourier n x)
      (circleMeasure.real (s ∩ (x + ·) ⁻¹' s) : ℂ) := by
  have h := translation_expansion (ind hs) x
  have he : ⟪ind hs, translate x (ind hs)⟫_ℂ = (circleMeasure.real (s ∩ (x + ·) ⁻¹' s) : ℂ) := by
    unfold ind
    change ⟪_, Lp.compMeasurePreserving (x + ·) (measurePreserving_add_left circleMeasure x) _⟫_ℂ = _
    rw [Lp.indicatorConstLp_compMeasurePreserving, L2.inner_indicatorConstLp_one_indicatorConstLp_one]
    rfl
  rwa [he] at h

theorem indicator_mass (hs : MeasurableSet s) :
    HasSum (fun n : ℤ => ‖fourierCoeff (ind hs) n‖ ^ 2) (circleMeasure.real s) := by
  apply Complex.hasSum_ofReal.mp
  have h := indicator_expansion hs 0
  rw [show ((0 : CircleTime) + ·) = id from funext zero_add,
    Set.preimage_id, Set.inter_self] at h
  simpa only [fourier_eval_zero, mul_one] using h

def weights (hs : MeasurableSet s) (n : ℤ) : ℝ :=
  ‖fourierCoeff (ind hs) n‖ ^ 2 / circleMeasure.real s

theorem weights_nonneg (hs : MeasurableSet s) (n : ℤ) : 0 ≤ weights hs n :=
  div_nonneg (sq_nonneg _) measureReal_nonneg

def law (hs : MeasurableSet s) : Measure ℤ :=
  Measure.sum fun n : ℤ => ENNReal.ofReal (weights hs n) • Measure.dirac n

theorem law_probability (hs : MeasurableSet s) (hpos : 0 < circleMeasure.real s) :
    IsProbabilityMeasure (law hs) := by
  have hm : HasSum (weights hs) 1 := by
    have h := (indicator_mass hs).div_const (circleMeasure.real s)
    rw [div_self hpos.ne'] at h
    exact h
  constructor
  simp only [law, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (weights_nonneg hs) hm.summable, hm.tsum_eq,
    ENNReal.ofReal_one]

/-- The law's Fourier transform is the normalized overlap of s and its translate. -/
theorem law_fourier (hs : MeasurableSet s) (x : CircleTime) :
    (∫ n : ℤ, fourier n x ∂law hs) =
      (circleMeasure.real (s ∩ (x + ·) ⁻¹' s) : ℂ) / (circleMeasure.real s : ℂ) := by
  unfold law
  refine (integral_sum_dirac (x := fun n : ℤ => n) (c := fun n => ENNReal.ofReal (weights hs n))
    (f := fun n => fourier n x) (fun _ => ENNReal.ofReal_ne_top)).trans ?_
  refine ((indicator_expansion hs x).div_const (circleMeasure.real s : ℂ)).congr_fun
    (fun n => ?_) |>.tsum_eq
  rw [ENNReal.toReal_ofReal (weights_nonneg hs n), Complex.real_smul, weights,
    Complex.ofReal_div, div_mul_eq_mul_div]

end IET.StripKernel

end
