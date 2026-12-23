module
public import Witness.TestFlip
public import Witness.OdoAvoid
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {C : Clock X} {T : ℕ → Tile}
    {ε : ℕ → ℝ} {η : ℝ}

theorem Clock.exhausts (C : Clock X) : Exhausts C.read :=
  ⟨fun {i _} h => ⟨fun a => a % C.P i,funext fun x => (C.compatible h x).symm⟩,C.generates⟩

theorem Placed.strong (h : Placed C T ε η) :
    StrongFlip (C.Q T).koopmanRep (pull (swap_measure C.R.measure) swap_twice) (along T C.P) :=
  strong_of_tests C.exhausts.fiber (T := C.Q T) (swap_measure C.R.measure) swap_twice h.eventual

theorem Placed.rigid (h : Placed C T ε η) :
    RigidDoubles (C.Q T).koopmanRep (along T C.P) :=
  h.strong.doubles (pull_involutive _ _)
end Witness
