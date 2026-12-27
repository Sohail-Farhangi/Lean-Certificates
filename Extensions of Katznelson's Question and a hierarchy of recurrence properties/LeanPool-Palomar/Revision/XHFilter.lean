module
public import Revision.XHEqual

/-! The paper's phase neighborhoods, including its divisibility test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions.Printed
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace


def Linear (f : Phase) :=
  ∃ (k : ℕ) (a : Fin k → ℝ) (p : Fin k → Time), (∀ i, Expr (p i)) ∧ f = lin a p

theorem residual (x : ℝ) : ‖(x : UnitAddCircle)‖ = |x - rnd x| := by
  rw [← norm_neg,← AddCircle.coe_neg,UnitAddCircle.norm_eq,round_eq,← abs_neg,down_eq,up,Int.cast_neg]
  congr 1
  ring

theorem divisible {d : ℕ} (hd : 0 < d) (v : ℤ)
    (h : ‖((v / (d : ℝ) : ℝ) : UnitAddCircle)‖ < 1 / (d : ℝ)) : (d : ℤ) ∣ v := by
  let x := (v:ℝ)/d
  have hp : 0 < (d:ℝ) := by positivity
  have he : |x - rnd x| * d < 1 := (lt_div_iff₀ hp).mp ((residual _).ge.trans_lt h)
  rw [← abs_of_pos hp,← abs_mul,sub_mul] at he
  have h0 : x * d = (v:ℝ) := div_mul_cancel₀ _ hp.ne'
  rw [h0,mul_comm] at he
  have hi : |v - (d:ℤ)*rnd x| < (1:ℤ) := by exact_mod_cast he
  exact ⟨rnd x,by rw [abs_lt] at hi; omega⟩

theorem phase_iff (W : Set ℤ) :
    W ∈ around ↔
      ∃ H : Set Phase, H.Finite ∧ (∀ f ∈ H, Linear f) ∧ ∃ η : ℝ, 0 < η ∧
        ∀ t : ℤ, (∀ f ∈ H, ‖(f t : UnitAddCircle)‖ < η) → t ∈ W := by
  simp only [residual,Linear,← real_iff]
  rfl


end Katznelson.Expressions.Printed
end
