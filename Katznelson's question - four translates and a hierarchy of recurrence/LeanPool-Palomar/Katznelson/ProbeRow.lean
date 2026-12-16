module
public import Katznelson.ProbeDistance

/-! The total cost of all exceptional entries in a single row is at most twice the exception budget. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

theorem row (x : Grid q) {a : Grid q} (he : Edge s d M a) (t : Fin r) :
    ‖array (x+a) t - ch 1 (root s)*array x t‖ ≤
      (4*m:ℕ)*(3/(M:ℝ)) + 2*d := by
  obtain ⟨B,hb,h⟩ := he
  let C := univ.filter fun j => (t,j) ∈ B
  have hC : C.card ≤ d := by
    apply le_trans _ hb
    exact card_le_card_of_injOn (Prod.mk t) (fun _ hj => (mem_filter.mp hj).2)
      (fun _ _ _ _ hh => congrArg Prod.snd hh)
  rw [array,array,mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hu (j : Point m) :
      ‖signal ((x+a) (t,j)) - ch 1 (root s)*signal (x (t,j))‖ ≤
        3/(M:ℝ) + if j ∈ C then 2 else 0 := by
    rw [Pi.add_apply,add_comm,sig_add,← sub_mul,norm_mul,signal_unit,mul_one]
    by_cases hj : j ∈ C
    · rw [ite_eq_left hj]
      apply (norm_sub_le _ _).trans
      rw [signal_unit,ch_norm,show (1:ℝ)+1=2 by norm_num]
      exact le_add_of_nonneg_left (by positivity)
    rw [ite_eq_right hj,add_zero]
    exact h _ (fun hh => hj (mem_filter.mpr ⟨mem_univ _,hh⟩))
  apply (sum_le_sum (s:=univ) (fun i _ => hu i)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,filter_mem_eq_inter,univ_inter,mul_comm _ (2:ℝ)]
  gcongr

end Katznelson.Probes
end
