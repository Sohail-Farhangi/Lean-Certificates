module
public import Revision.EHFiniteObservableEntropy
public import Mathlib.Tactic.Ring

/-! Entropy of a normalized finite weight. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal



variable {A B : Type} [Fintype A] [Fintype B]

theorem rescale_entropy (p : A → ℝ) (s : ℝ) (hs : 0 < s) (h : ∑ a, p a = s) :
    s * shannonEntropy (fun a => p a / s) = shannonEntropy p + s * Real.log s := by
  have he (a) : s * (p a / s * Real.log (p a / s)) =
      p a * Real.log (p a) - p a * Real.log s := by
    by_cases ha : p a = 0
    · simp [ha]
    rw [Real.log_div ha hs.ne',← mul_assoc,mul_div_cancel₀ _ hs.ne',mul_sub]
  unfold shannonEntropy
  rw [mul_neg,mul_sum]
  simp only [he,sum_sub_distrib,← sum_mul,h,neg_sub]
  ring

end Katznelson.TailBound
end
