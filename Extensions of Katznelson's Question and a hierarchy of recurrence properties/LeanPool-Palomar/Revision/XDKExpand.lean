module
public import Katznelson.ShearCalculations

/-! The integral binomial expansion in §1.4. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Finset
open Set Filter Topology Function
open TopologicalSpace

theorem choose_step (n j : ℕ) :
    (n:ℤ) * n.choose j = (j:ℤ) * n.choose j + (j+1:ℤ) * n.choose (j+1) := by
  have e := Nat.add_one_mul_choose_eq n j
  rw [Nat.choose_succ_succ] at e
  have h := congrArg (fun m : ℕ => (m:ℤ)) e
  push_cast at h
  linarith

theorem expand_power (s : ℕ) : ∃ c : Fin (s+1) → ℤ, ∀ n : ℕ,
    (n:ℤ)^(s+1) = ∑ j, c j * (n.choose (j.val+1) : ℤ) := by
  induction s with
  | zero =>
    exact ⟨fun _ => 1, fun n => by simp⟩
  | succ s ih =>
    obtain ⟨c, hc⟩ := ih
    let a : Fin (s+1) → ℤ := fun j => c j * (↑(j.val+1) : ℤ)
    let b : Fin (s+1) → ℤ := fun j => c j * (↑(j.val+2) : ℤ)
    refine ⟨fun i => Fin.snoc (α := fun _ => ℤ) a 0 i + Fin.cons (α := fun _ => ℤ) 0 b i, ?_⟩
    intro n
    simp only [add_mul, Finset.sum_add_distrib]
    rw [Fin.sum_univ_castSucc (f := fun i => Fin.snoc (α := fun _ => ℤ) a 0 i * (n.choose (i.val+1) : ℤ)),
        Fin.sum_univ_succ (f := fun i => Fin.cons (α := fun _ => ℤ) 0 b i * (n.choose (i.val+1) : ℤ))]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ,
      Fin.val_castSucc, Fin.val_succ, zero_mul, add_zero, zero_add]
    rw [← sum_add_distrib, pow_succ', hc, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp [a, b]
    rw [mul_left_comm, choose_step, mul_add]
    push_cast
    ring

end Katznelson.Steps.Skew
end
