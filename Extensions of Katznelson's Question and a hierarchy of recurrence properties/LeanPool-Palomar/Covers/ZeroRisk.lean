module
public import Covers.RestrictCalm
public import Covers.Increment

/-! The one-bit variances vanish simultaneously at every sufficiently late rank. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal

open Belief Belief.Law
variable {B} {μ : ProbabilityMeasure D.X}

theorem risk_ae (h : B.flow.InvariantLaw μ) {n t : ℕ} (ht : n ≤ t) (k : ℕ) :
    ∀ᵐ x ∂limited μ n, risk k t x = 0 := by
  have eq : mean μ n k t = 0 := by
    apply vanishing (mean μ n k) k n _ _ _ _ t ht
    · exact fun _ => integral_nonneg fun x => (risk_bound _ _ x).1
    · intro i
      have hu := integral_mono (intg (risk_cont k i)) (integrable_const (1:ℝ))
        (μ:=limited μ n) (fun x => (risk_bound _ _ x).2)
      rw [integral_const,smul_eq_mul,mul_one] at hu
      exact hu.trans (limited_mass μ n)
    · intro i hi
      have hn : 0 ≤ ∫ x, corr k i x ^ 2 ∂limited μ n := integral_nonneg fun _ => sq_nonneg _
      rw [mean_inc h k hi] at hn
      linarith
    · intro i hi hh
      rw [← mean_inc h k hi,corr_same hh]
      exact square_mean (risk_cont _ _) (limited_mass μ n)
  exact (integral_eq_zero_iff_of_nonneg (fun x => (risk_bound k t x).1)
    (intg (risk_cont _ _))).mp eq

end Katznelson.Eleven.Tempo
end
