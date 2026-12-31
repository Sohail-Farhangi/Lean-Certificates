module

public import PMix.Rare
public import PMix.Family

/-! # Conditional expectations with the weight of the entire prefix -/
@[expose] public section
noncomputable section
open PMix.Window Finset
open scoped Classical
namespace PMix.Tree.Dictionary

variable {ι : Type*} [Fintype ι] (P : Dictionary ι) (f : ℕ → Prop)

theorem future_trials (bad : ℕ → List ι → Prop) (b : ℕ) (u : List ι) (n : ℕ) :
    (P.law f bad).future b u n =
    P.mass f u * (P.trials f).ev u.length n (fun w ↦ flagOf (bad b (u ++ w))) := by
  induction n generalizing u with
  | zero =>
    by_cases he : bad b u <;> simp [Avoidance.future,law,Trials.ev,flagOf,he]
  | succ n ih =>
    rw [Avoidance.future,Trials.ev,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ih,P.append,mul_assoc,List.length_append,List.length_singleton]
    simp only [List.append_assoc,List.singleton_append]
    rfl

theorem trials_free : P.trials (fun _ ↦ False) = P.iid := by
  have he : P.step (fun _ ↦ False) = fun _ ↦ P.free := by funext j i; simp [step]
  unfold trials iid
  congr

end PMix.Tree.Dictionary
