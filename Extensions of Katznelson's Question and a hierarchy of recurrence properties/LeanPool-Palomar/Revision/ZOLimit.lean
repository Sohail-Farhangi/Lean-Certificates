module
public import Revision.AAction

/-! A decaying bound for the square displacement at the successor times forces a quiet vector to be fixed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Rotate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {V : Times} {P : Plane} {x : P.H}
theorem conclude (hx : Quiet V P x) {n : ℕ → ℕ}
    (hn : ∀ i, (n i : ℤ) ∈ V i)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (C : ℝ)
    (h : ∀ i, ‖P.U (b (n i+1)) x - x‖^2 ≤ c i * C) :
    P.U (b 1) x = x := by
  have ht := (P.U (b 1)).continuous.continuousAt.tendsto.comp (hx _ hn)
  have hs : Tendsto (fun i => ‖P.U (b (n i+1)) x - x‖^2) atTop
      (𝓝 (‖P.U (b 1) x - x‖^2)) := by
    apply Tendsto.pow _ 2
    apply Tendsto.norm
    apply Tendsto.sub_const
    simpa only [Function.comp_def,← P.u_add,add_comm (b 1),← b_add] using ht
  have hp := hc.mul_const C
  rw [zero_mul] at hp
  have hv := le_of_tendsto_of_tendsto' hs hp h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv (sq_nonneg _))))
end Rotate

end Katznelson.Lifting.Averaging.ZeroMean
end
