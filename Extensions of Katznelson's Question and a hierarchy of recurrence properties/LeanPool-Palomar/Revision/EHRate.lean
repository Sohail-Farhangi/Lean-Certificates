module
public import Revision.EHShift

/-! The decreasing increments of name entropy and a lower bound uniform in the length of the conditioning window. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting
variable {Z : Process} {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {f : Z.Y → A}

def incr (Z : Process) {A : Type} [Fintype A] (f : Z.Y → A) (k : ℕ) :=
  info Z f (1+k) - info Z f k

def rate (Z : Process) {A : Type} [Fintype A] (f : Z.Y → A) := ⨅ m, incr Z f m

theorem incr_pos (hf : Measurable f) (m : ℕ) : 0 ≤ incr Z f m := by
  rw [incr,gap_eq hf]
  exact cost_nonneg _ ((name_meas hf m).comp (Z.mp 1).measurable) (name_meas hf 1)

theorem incr_anti (hf : Measurable f) : Antitone (incr Z f) := by
  intro i j h
  rw [incr,incr,gap_eq hf,gap_eq hf]
  exact cost_anti _ ((name_meas hf i).comp (Z.mp 1).measurable) (name_meas hf 1)
    ((name_meas hf j).comp (Z.mp 1).measurable) (longer h _)

theorem rate_le (hf : Measurable f) (k : ℕ) : rate Z f ≤ incr Z f k :=
  ciInf_le (show BddBelow (Set.range (incr Z f)) from
    ⟨0,by rintro _ ⟨i,rfl⟩; exact incr_pos hf i⟩) k

theorem rate_lower (hf : Measurable f) (n m : ℕ) :
    (n:ℝ)*rate Z f ≤ info Z f (n+m) - info Z f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,show n+1+m = 1+(n+m) by omega]
    have ht := rate_le hf (n+m)
    unfold incr at ht
    linarith

end Katznelson.TailBound
end
