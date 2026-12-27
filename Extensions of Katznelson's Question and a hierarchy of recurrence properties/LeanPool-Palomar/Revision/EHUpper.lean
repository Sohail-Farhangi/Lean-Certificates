module
public import Revision.EHRate

/-! Near-optimal upper bounds for all windows from a sufficiently long context. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting
variable {Z : Process} {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {f : Z.Y → A}

theorem upper_context (hf : Measurable f) {ε : ℝ} (he : 0 < ε) (w : ℕ) :
    ∃ m ≥ w, ∀ n : ℕ, info Z f (n+m) ≤ info Z f m + (n:ℝ)*(rate Z f + ε) := by
  obtain ⟨k,hk⟩ := exists_lt_of_ciInf_lt (f:=incr Z f) (lt_add_of_pos_right (rate Z f) he)
  let m := max k w
  refine ⟨m,le_max_right _ _,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,show n+1+m = 1+(n+m) by omega]
    have ht := (incr_anti hf (show k ≤ n+m from (le_max_left k w).trans
      (Nat.le_add_left m n))).trans hk.le
    unfold incr at ht
    linarith

end Katznelson.TailBound
end
