module

public import PCoeff.Average
public import PCoeff.PairBounds

/-! # Sampling displacement vectors and time parameters -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Law
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : Law ι) (Q : Law κ)


def prod : Law (ι × κ) where
  w i := P.w i.1 * Q.w i.2
  nn i := mul_nonneg (P.nn _) (Q.nn _)
  one := by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum,P.one,Q.one]

theorem prod_avg (f : ι × κ → ℝ) :
    (P.prod Q).avg f = P.avg (fun i ↦ Q.avg fun j ↦ f (i,j)) := by
  simp only [avg,prod,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

def Bound (y : ι → Space d) (b A : ℝ) :=
  ∀ x : Space d, ∀ R : ℝ, b ≤ R → P.prob {i | ‖y i - x‖ ≤ R} ≤ A * R^d

def Spread (t : ι → ℝ) (τ J : ℝ) :=
  ∀ x : ℝ, P.prob {i | |t i - x| ≤ τ} ≤ J*τ

theorem prob_nonneg (V : Set ι) : 0 ≤ P.prob V :=
  P.pos fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem prob_univ : P.prob Set.univ = 1 := by
  simp [prob]

end Law

end Radial

end PMix.Fixed
