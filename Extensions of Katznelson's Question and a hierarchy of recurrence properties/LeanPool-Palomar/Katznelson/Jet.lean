module
public import Katznelson.DenseTurns
public import Mathlib.Algebra.Group.ForwardDiff

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

def jet (s : ℕ) (α : ℝ) (x : ℝ) : Stream :=
  fun i => (↑(((fwdDiff (1:ℝ))^[s-i] fun r => r^(s+1)) x * α) : UnitAddCircle)

theorem jet_top (s : ℕ) (α : ℝ) (x : ℝ) :
    jet s α x s = (↑(x^(s+1) * α) : UnitAddCircle) := by simp [jet]

def speed (s : ℕ) (α : ℝ) : UnitAddCircle := ↑(((s+1).factorial:ℝ)*α)

theorem jet_move (s : ℕ) (α : ℝ) (x : ℝ) (i : ℕ) (hi : i ≤ s) :
    step (speed s α) (jet s α x) i = jet s α (x+1) i := by
  let p (n : ℕ) := (fwdDiff (1:ℝ))^[n] fun r => r^(s+1)
  have he (n : ℕ) : p n x + p (n+1) x = p n (x+1) := by
    unfold p
    rw [iterate_succ_apply',fwdDiff]
    ring
  cases i with
  | zero =>
    have hp : p (s+1) x = (s+1).factorial := by
      unfold p
      rw [fwdDiff_iter_eq_factorial]
      simp
    rw [step,jet,jet,speed,Nat.sub_zero,← AddCircle.coe_add,← add_mul]
    rw [← hp]
    exact congrArg (fun t : ℝ => (↑(t*α) : UnitAddCircle)) (he s)
  | succ i =>
    rw [step,jet,jet,jet,← AddCircle.coe_add,← add_mul]
    rw [show s-i = s-(i+1)+1 by omega]
    exact congrArg (fun t : ℝ => (↑(t*α) : UnitAddCircle)) (he _)

end Katznelson.Steps
end
