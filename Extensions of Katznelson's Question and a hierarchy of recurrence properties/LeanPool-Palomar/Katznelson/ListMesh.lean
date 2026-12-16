module
public import Katznelson.MatchStable
public import Katznelson.RouteFrame
public import Katznelson.GateShare
public import Katznelson.ListMean

/-! The error budget pays once for each matched slot and once for each tested label at every time in the observation window. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

abbrev Wing (t : ℕ) := (i : Fin t) × Fin (q i.val)
abbrev Axle := Bool × Bool
abbrev Slot (t : ℕ) := Axle ⊕ (Bool × Wing t)

def window (t : ℕ) := Icc (-(t:ℤ)) t
def rate (t : ℕ) : ℝ := 1/((t:ℝ)+1)

def costAt (t : ℕ) (α : ℝ) : ℝ :=
  Fintype.card (Slot t) * (2*α) + Fintype.card Axle * (2*α)

theorem choose_error (t : ℕ) :
    ∃ α : ℝ, 0 < α ∧ (window t).card * costAt t α ≤ rate t := by
  let M : ℝ := (window t).card * (Fintype.card (Slot t) * (2:ℝ) + Fintype.card Axle * 2)
  have hm : 0 ≤ M := by unfold M; positivity
  have hr : 0 < rate t := by unfold rate; positivity
  refine ⟨rate t/(M+1),by positivity,?_⟩
  have h := mul_le_mul_of_nonneg_right (show M ≤ M+1 by linarith)
    (by positivity : 0 ≤ rate t / (M+1))
  rw [mul_div_cancel₀ _ (by positivity : M+1 ≠ 0)] at h
  unfold costAt
  convert h using 1
  unfold M
  ring

end Katznelson.Refresh
end
