module
public import Katznelson.ShearClass
public import Katznelson.ShearBox
public import Katznelson.ShearMinimal

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

theorem binomial (α : UnitAddCircle) (n j : ℕ) :
    (step α)^[n] 0 j = n.choose (j+1) • α := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    cases j with
    | zero =>
      rw [step,ih]
      simp [succ_nsmul]
    | succ j =>
      rw [step,ih,ih,Nat.choose_succ_succ,add_smul,add_comm]

theorem binomial_torus (k : ℕ) (α : ℝ) (n : ℕ) (j : Fin k) :
    (skewShift k α)^[n] 0 j = n.choose (j.val+1) • (↑α : UnitAddCircle) := by
  rw [show (0 : Torus k) = take k 0 from rfl,skew_many]
  exact binomial _ _ _

end Katznelson.Steps.Skew
end
