module
public import Katznelson.Adjust
public import Mathlib.Combinatorics.Pigeonhole

/-! The auxiliary component of a main step. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset
variable {n r d : ℕ}

structure Axis (n r : ℕ) where
  lead : Fin n
  rest : Finset (Fin n)
  skip : lead ∉ rest
  size : rest.card = r

def Axis.delta {W : Type} [AddCommGroup W] (p : Axis n r) (w : Fin n → W) :=
  ∑ b ∈ p.rest, (w p.lead - w b)

theorem cluster (d r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 0 < n ∧ ∀ w : Fin n → Target d, ∃ p : Axis n r, ‖p.delta w‖ < η := by
  classical
  let δ := η / ((r:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨L,c,hc⟩ := small_cells d hd
  let n := L*r+1
  refine ⟨n,Nat.succ_pos _,fun w => ?_⟩
  obtain ⟨a,ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (c ∘ w)
    (n := r) (by simp [n])
  let U := univ.filter fun i => (c ∘ w) i = a
  change r < U.card at ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < U.card from Nat.zero_le _ |>.trans_lt ha)
  have hu : r ≤ (U.erase b).card := by rw [card_erase_of_mem hb]; omega
  obtain ⟨J,hJ,hcard⟩ := exists_subset_card_eq hu
  refine ⟨⟨b,J,fun h => notMem_erase b U (hJ h),hcard⟩,?_⟩
  change ‖∑ j ∈ J, (w b - w j)‖ < η
  apply (norm_sum_le _ _).trans_lt
  apply (sum_le_sum (g := fun _ => δ) (fun i hi => ?_)).trans_lt
  · rw [sum_const,hcard,nsmul_eq_mul]
    have he : δ * ((r:ℝ)+1) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  exact (hc _ _ ((mem_filter.mp hb).2.trans
    (mem_filter.mp (mem_erase.mp (hJ hi)).2).2.symm)).le

end Katznelson.FiniteRotation
end
