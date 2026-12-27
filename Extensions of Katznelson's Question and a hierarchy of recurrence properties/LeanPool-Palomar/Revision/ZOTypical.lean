module
public import Revision.ATypical

/-! A uniform estimate at a typical point is valid almost everywhere, even if its constant was chosen after the point. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Rotate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : Plane}
theorem transport (he : P.ergodic)
    {C : P.X → ℝ} (hc : Measurable C)
    {D : ℕ → P.X → ℝ} (hd : ∀ n, Measurable (D n)) :
    ∀ᵐ x ∂P.μ, ∀ n : ℕ, ∀ r : ℝ, (∀ a : Pair, D n (P.S a x) ≤ r * C (P.S a x)) →
      ∀ᵐ y ∂P.μ, D n y ≤ r * C y := by
  refine ae_all_iff.mpr fun n => ?_
  filter_upwards [typical he ((hd n).prodMk hc)] with x hx r hr
  filter_upwards [hx] with y hy
  let S : Set (ℝ × ℝ) := {u | u.1 ≤ r*u.2}
  have hS : IsClosed S := isClosed_le continuous_fst (continuous_const.mul continuous_snd)
  exact closure_minimal (t:=S) (by rintro _ ⟨a,rfl⟩; exact hr a) hS hy
end Rotate

end Katznelson.Lifting.Averaging.ZeroMean
end
