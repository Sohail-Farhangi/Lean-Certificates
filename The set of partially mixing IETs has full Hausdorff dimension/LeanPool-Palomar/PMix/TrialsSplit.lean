module

public import PMix.Trials

/-! # Splitting sums and ignoring unused tails -/
@[expose] public section
noncomputable section
open Finset
namespace PMix.Tree.Trials

variable {ι : Type*} [Fintype ι] (P : Trials ι)

theorem ev_sum {α : Type*} (s : Finset α) (f : α → List ι → ℝ) (j n : ℕ) :
    P.ev j n (fun w ↦ ∑ i ∈ s, f i w) = ∑ i ∈ s, P.ev j n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.const]
  | @insert i s hi ih => simp only [sum_insert hi,P.add,ih]

theorem agree {Q : Trials ι} {j n : ℕ} (h : ∀ i, j ≤ i → i < j+n → P.prob i = Q.prob i)
    (f : List ι → ℝ) : P.ev j n f = Q.ev j n f := by
  induction n generalizing j f with
  | zero => rfl
  | succ n ih =>
    rw [ev,ev,h j le_rfl (by omega)]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [ih (j := j+1) (fun i hi he ↦ h i (by omega) (by omega))]

theorem extend {j n m : ℕ} (f : List ι → ℝ) (g : List ι → ℝ) (C : ℝ)
    (h : ∀ u, u.length = n →
      P.ev (j+n) m (fun v ↦ g (u ++ v)) ≤ f u * C) :
    P.ev j (n+m) g ≤ P.ev j n f * C := by
  rw [P.split,mul_comm (P.ev _ _ _),← P.scale]
  exact P.mono fun u hu ↦ (h u hu).trans_eq (mul_comm _ _)

theorem tail {j n m : ℕ} (f : List ι → ℝ) (hn : n ≤ m) :
    P.ev j m (fun w ↦ f (w.take n)) = P.ev j n f := by
  rw [← Nat.add_sub_of_le hn,P.split]
  apply P.congr
  intro u hu
  simp only [← hu,List.take_left,P.const]

end PMix.Tree.Trials
