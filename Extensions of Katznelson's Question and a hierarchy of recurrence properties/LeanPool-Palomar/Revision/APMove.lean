module
public import Revision.APTools

/-! Averaging an approximating weight against an interval does not spoil its uniform estimates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
namespace Weight
variable (α β : Weight)

theorem spread {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℤ → E} {x : E}
    {δ : ℝ} (h : ∀ n, dist (β.avg (fun k => F (n+k))) x ≤ δ) (n : ℤ) :
    dist ((β.mix α).avg (fun k => F (n+k))) x ≤ δ := by
  rw [avg_swap,avg_mix]
  apply bound
  intro i
  simp only [← add_assoc]
  exact h _

theorem late {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℤ → E} {x : E}
    {δ : ℝ} (h : ∀ n, dist (β.avg (fun k => F (n+k))) x ≤ δ) :
    dist ((α.mix β).avg F) x ≤ δ := by
  rw [avg_mix]
  exact bound _ (fun _ => h _)
end Weight

end Katznelson.Lifting.Averaging
end
