module
public import Revision.AWRunTrend

/-! Invariance under every fixed integer shift of the new coordinate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh

namespace Run
variable (B : Run) (M : Mean Key)

theorem shift_law {f : Key → ℝ} (hf : Bnd f) (n : ℤ) :
    (B.law M).E (fun x => f (drift n x)) = (B.law M).E f := by
  obtain ⟨c,hc⟩ := hf
  let g (t : ℤ) := (B.law M).E (fun x => f (drift t x))
  have ht (h : ℤ) : Tendsto (fun i => (B.atI i).avg
      (fun t => M.E (fun x => f (stamp i (t+h) x)))) along (𝓝 (g h)) :=
    B.law_limit M (f:=fun x => f (drift h x)) ⟨c,fun _ => hc _⟩
  have step (h : ℤ) : g (h+1) = g h := by
    have hh := B.stable (fun i t => M.E (fun x => f (stamp i (t+h) x))) c
      (fun _ _ => M.bound (fun _ => hc _))
    simp only [add_right_comm _ (1:ℤ) h,add_assoc] at hh
    exact sub_eq_zero.mp (tendsto_nhds_unique ((ht (h+1)).sub (ht h)) hh)
  change g n = _
  induction n using Int.induction_on with
  | zero =>
    have he : drift 0 = id := by
      funext x j
      cases j with
      | zero => simp [drift,stamp]
      | succ => rfl
    simp [g,he]
  | succ i ih => rw [step,ih]
  | pred i ih => rw [← step,sub_add_cancel,ih]

end Run
end Walsh

end Katznelson.Lifting.Averaging
end
