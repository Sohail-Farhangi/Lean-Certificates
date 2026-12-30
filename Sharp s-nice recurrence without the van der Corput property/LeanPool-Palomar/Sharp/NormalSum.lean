module

public import Sharp.FiniteLaw

/-! # Two-coordinate sum in a multivariate normal law -/

@[expose] public section

noncomputable section
open MeasureTheory Matrix WithLp Module ProbabilityTheory

namespace Sharp

open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]

theorem sum_law {S : Matrix I I ℝ} (hS : S.PosSemidef) (i j : I) :
    MeasurePreserving (fun x : I → ℝ => x i + x j) (normalLaw S : Measure (I → ℝ))
      (gaussianReal 0 (S i i + 2 * S i j + S j j).toNNReal) where
  measurable := by fun_prop
  map_eq := by
    change (((multivariateGaussian 0 S).map ofLp).map _) = _
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    let p := EuclideanSpace.proj (𝕜 := ℝ) (ι := I)
    change (multivariateGaussian 0 S).map (p i + p j) = _
    rw [IsGaussian.map_eq_gaussianReal, ContinuousLinearMap.integral_comp_id_comm,
      integral_id_multivariateGaussian, map_zero]
    · have hl (k : I) : MemLp (fun x : EuclideanSpace ℝ I => x k) 2
          (multivariateGaussian 0 S) :=
        (p k).comp_memLp' IsGaussian.memLp_two_id
      change gaussianReal 0 (Var[fun x => x i + x j; multivariateGaussian 0 S]).toNNReal = _
      rw [variance_fun_add (hl i) (hl j), variance_eval_multivariateGaussian hS,
        variance_eval_multivariateGaussian hS, covariance_eval_multivariateGaussian hS]
    · exact IsGaussian.integrable_id

end Sharp
