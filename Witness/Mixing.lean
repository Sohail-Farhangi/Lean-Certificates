module
public import Witness.FixedFlip
public import Witness.Descend
/-! The two mixing conclusions, in the exact vector formulations of
Theorem A. -/
@[expose] public section
noncomputable section
namespace Witness.Tower
open MeasureTheory Filter
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem Ready.weak (h : Ready C T ε η) (hr : Recurring (along T C.P)) :
    WeaklyMixing ((rigidPlan C T).system T) := by
  intro f hf
  exact Plan.constant (B := rigidPlan C T) h.toSpaceRoom
    (flat_invariant h hf) ((flat_flip h.toSpaceRoom).strong.fixed hr.colors hf)

theorem Irregular.mild (hi : Irregular B T ε) (h : Ready C T ε η)
    (hr : Recurring (along T C.P))
    (hw : Equation14 (B.system T).koopmanRep (B.V T) (along T C.P)) :
    MildlyMixing (B.system T) := by
  intro f hf
  have he := hi.invariant h hf
  exact Plan.constant (B := B) h.toSpaceRoom he (hw.fixed hr.times he)
end Witness.Tower
