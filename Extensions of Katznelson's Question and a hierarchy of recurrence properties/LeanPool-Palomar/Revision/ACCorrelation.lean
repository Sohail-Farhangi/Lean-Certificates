module
public import Revision.ACSplit
public import Revision.ACShift

/-! A real correlation at any two shifts is a continuous readout of the reduced product. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree
open scoped ComplexConjugate
namespace Clock
namespace Word
variable {Z : Process}

theorem both_value (w : Word Z) (q : Poly) (a c n : ℤ) :
    ⟪x w (n+a),x w (n+c)⟫ = Signal.value Z (x (both q a c w) n) := by
  let g := (raw w (n+c)).pair (raw w (n+a)).bar
  have he : raw (both q a c w) n = g.turn (-(q.eval n)) := by
    apply Signal.ext
    intro y
    rw [both,raw_append,raw_conj,raw_move,raw_move]
    rfl
  rw [x,x,x,he,Signal.turn_value,Signal.inner_vec,Signal.read]
  rfl

theorem correlations (w : Word Z) (q : Poly) (a c : ℤ) :
    Read (x (clean (both q a c w))) (fun n => ⟪x w (n+a),x w (n+c)⟫) := by
  obtain ⟨φ,h⟩ := multiplier (both q a c w)
  exact ⟨(Signal.value Z).comp φ,fun n => by simpa only [ContinuousLinearMap.comp_apply,h] using both_value w q a c n⟩
end Word
end Clock

end Katznelson.Lifting.Averaging
end
