module

public import PCoeff.Tape

/-! # The measurable events of reading a finite block -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Tape
open Pressure
variable {ι : Type} {j n m : ℕ} {l i : ℤ}


def event (l : ℤ) (E : Set (Word ι n)) := {ξ : Path ι | part ξ l n ∈ E}
def letterAt (l : ℤ) (w : Word ι n) := {ξ : Path ι | part ξ l n = w}

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

omit [Countable ι] [MeasurableSingletonClass ι] in
theorem meas_part (l : ℤ) (n : ℕ) : Measurable (fun ξ : Path ι ↦ part ξ l n) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

theorem meas_event (l : ℤ) (E : Set (Word ι n)) : MeasurableSet (event l E) :=
  (Set.to_countable E).measurableSet.preimage (meas_part l n)

omit [Countable ι] in
theorem meas_at (l : ℤ) (w : Word ι n) : MeasurableSet (letterAt l w) :=
  (measurableSet_singleton w).preimage (meas_part l n)

end Tape
end PMix.Fixed
