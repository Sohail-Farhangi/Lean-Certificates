module
public import Katznelson.JointStream

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

variable {i : ℕ}

def Match (i : ℕ) (a b : Stream) := ∀ j < i, b j = a j
variable {a b : Stream} {α : UnitAddCircle}

theorem Match.lower (h : Match (i+1) a b) : Match i a b :=
  fun j hj => h j (by omega)

theorem Match.step (h : Match i a b) : Match i (Steps.step α a) (Steps.step α b) := by
  intro j hj
  cases j with
  | zero => simp only [Steps.step,h _ hj]
  | succ j => simp only [Steps.step,h _ hj,h j (by omega)]

theorem Match.run (h : Match i a b) (n : ℕ) :
    Match i ((Steps.step α)^[n] a) ((Steps.step α)^[n] b) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply']; exact ih.step

theorem Match.stays (h : Match i a b) (n : ℕ) :
    (Steps.step α)^[n] b i - (Steps.step α)^[n] a i = b i - a i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    cases i with
    | zero => rwa [Steps.step,Steps.step,add_sub_add_right_eq_sub]
    | succ i =>
      rw [Steps.step,Steps.step,h.run (α := α) n _ (Nat.lt_succ_self _),add_sub_add_right_eq_sub,ih]

theorem Match.grows (h : Match i a b) (n : ℕ) :
    (Steps.step α)^[n] b (i+1) - (Steps.step α)^[n] a (i+1) =
      b (i+1) - a (i+1) + n • (b i - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',Steps.step,Steps.step,
      add_sub_add_comm,ih,h.stays,add_assoc,succ_nsmul]

end Katznelson.Steps
end
