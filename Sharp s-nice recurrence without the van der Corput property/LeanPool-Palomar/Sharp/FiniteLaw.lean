module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Finite Gaussian laws under arbitrary index maps -/

@[expose] public section

noncomputable section
open MeasureTheory Matrix WithLp Module ProbabilityTheory

namespace Sharp

open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [Fintype J]

/-- Pulling back a vector along any index map, not necessarily injective. -/
def selectCLM (f : J → I) : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => EuclideanSpace.proj (𝕜 := ℝ) (f j))

omit [Fintype I] [Fintype J] in
@[simp] theorem selectCLM_apply (f : J → I) (x : EuclideanSpace ℝ I) (j : J) :
    selectCLM f x j = x (f j) := rfl

variable [DecidableEq I] [DecidableEq J]

/-- This extends the argument for `measurePreserving_restrict₂_multivariateGaussian`
in mathlib's Gaussian/Multivariate.lean (Rémy Degenne, Etienne Marion; Apache 2.0)
from nested finite sets to arbitrary finite reindexings. -/
theorem select_gaussian {S : Matrix I I ℝ} (hS : S.PosSemidef) (f : J → I) :
    MeasurePreserving (selectCLM f) (multivariateGaussian 0 S)
      (multivariateGaussian 0 (S.submatrix f f)) where
  measurable := by fun_prop
  map_eq := by
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian, map_zero]
      exact IsGaussian.integrable_id
    rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun J ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov, covariance_map]
    · have he (i : J) : (fun u => ⟪(EuclideanSpace.basisFun J ℝ).toBasis i, u⟫) ∘
          selectCLM f = fun u => u (f i) := by ext; simp [PiLp.inner_apply]
      simp_rw [he, covariance_eval_multivariateGaussian hS,
        covarianceBilin_multivariateGaussian (hS.submatrix _)]
      simp
    any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
    · fun_prop
    · exact IsGaussian.memLp_two_id

/-- Centered law on a finite product of real lines. -/
def normalLaw (S : Matrix I I ℝ) : ProbabilityMeasure (I → ℝ) :=
  ⟨(multivariateGaussian 0 S).map ofLp, inferInstance⟩

theorem select_law {S : Matrix I I ℝ} (hS : S.PosSemidef) (f : J → I) :
    MeasurePreserving (fun (x : I → ℝ) j => x (f j)) (normalLaw S : Measure (I → ℝ))
      (normalLaw (S.submatrix f f) : Measure (J → ℝ)) where
  measurable := by fun_prop
  map_eq := by
    change (((multivariateGaussian 0 S).map ofLp).map _) =
      (multivariateGaussian 0 (S.submatrix f f)).map ofLp
    rw [← (select_gaussian hS f).map_eq, Measure.map_map, Measure.map_map]
    · rfl
    all_goals fun_prop

theorem eval_law {S : Matrix I I ℝ} (hS : S.PosSemidef) (i : I) :
    MeasurePreserving (fun x : I → ℝ => x i) (normalLaw S : Measure (I → ℝ))
      (gaussianReal 0 (S i i).toNNReal) where
  measurable := measurable_pi_apply i
  map_eq := by
    change (((multivariateGaussian 0 S).map ofLp).map _) = _
    rw [Measure.map_map (measurable_pi_apply i) (by fun_prop)]
    exact (measurePreserving_eval_multivariateGaussian hS (i := i) (μ := 0)).map_eq

end Sharp
