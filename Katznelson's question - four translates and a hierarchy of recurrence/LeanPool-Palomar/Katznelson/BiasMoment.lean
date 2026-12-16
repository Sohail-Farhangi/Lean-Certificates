module
public import Katznelson.BiasTerms

/-! A direct even-moment bound for uniform independent samples. It applies without restrictions on the order of the nontrivial character. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [AddCommGroup G] [Fintype G]

theorem moments {ψ : Dual G} (hp : ψ ≠ 0) (k : ℕ) :
    ∑ z : I → G, ‖∑ i, ψ (z i)‖^(2*k) ≤
      ((Fintype.card I:ℝ)^k * (k:ℝ)^(2*k)) * Fintype.card (I → G) := by
  classical
  let A : Finset (Slots k → I) := univ.filter fun u => ∀ j, ¬Alone u j
  have small : (A.card:ℝ) ≤ (Fintype.card I:ℝ)^k * (k:ℝ)^(2*k) := by
    exact_mod_cast few A (fun _ h => (mem_filter.mp h).2)
  have he : ((∑ z : I → G, ‖∑ i, ψ (z i)‖^(2*k) : ℝ) : ℂ) =
      ∑ u ∈ A, ∑ z : I → G, word ψ u z := by
    rw [Complex.ofReal_sum]
    have hw (z : I → G) : ((‖∑ i, ψ (z i)‖^(2*k):ℝ):ℂ) =
        ∑ u : Slots k → I, word ψ u z := by
      rw [pow_mul,Complex.ofReal_pow,word_sum]
    simp_rw [hw]
    rw [sum_comm]
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro u _ hu
    simp only [mem_filter,mem_univ,true_and,not_forall,not_not] at hu
    obtain ⟨j,hj⟩ := hu
    exact cancels hp hj
  have hn : 0 ≤ ∑ z : I → G, ‖∑ i, ψ (z i)‖^(2*k) := sum_nonneg (by intros; positivity)
  rw [← Real.norm_of_nonneg hn,← Complex.norm_real,he]
  apply (norm_sum_le _ _).trans
  have bound (u : Slots k → I) :
      ‖∑ z : I → G, word ψ u z‖ ≤ (Fintype.card (I → G) : ℝ) :=
    (norm_sum_le _ _).trans (by simp [word_unit])
  apply (sum_le_sum (s:=A) (fun u _ => bound u)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right small (by positivity)

end Katznelson.Channels
end
