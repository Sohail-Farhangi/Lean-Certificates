module
public import Katznelson.BandMean

/-! Independent uniform choices on a product, written as ordinary complex means. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J]

theorem mean_prod (f : I × J → ℂ) :
    mean f = mean (fun i => mean (fun j => f (i,j))) := by
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring

theorem mean_pi [DecidableEq I] {U : I → Type} [∀ i, Fintype (U i)] (f : ∀ i, U i → ℂ) :
    mean (fun u : ∀ i, U i => ∏ i, f i (u i)) = ∏ i, mean (f i) := by
  unfold mean
  rw [prod_div_distrib,Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod]

theorem mean_times (f : I → ℂ) (g : J → ℂ) :
    mean (fun z : I × J => f z.1 * g z.2) = mean f * mean g := by
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm,sum_mul]
  simp only [← mul_sum]

theorem mean_small (f : I → ℂ) (h : ∀ i, ‖f i‖ ≤ 1) : ‖mean f‖ ≤ 1 := by
  cases isEmpty_or_nonempty I with
  | inl _ => simp [mean]
  | inr hi =>
    rw [mean,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
    exact (norm_sum_le _ _).trans (by simpa using sum_le_sum (s:=univ) (fun i _ => h i))

theorem mean_trivial [Nonempty I] : mean (fun _ : I => 1) = 1 := by
  simp [mean]

end Katznelson.Channels
end
