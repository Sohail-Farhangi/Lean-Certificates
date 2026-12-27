module

public import Mathlib.Dynamics.Minimal
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace Witness

/-- No zero time counts as a return. -/
def UnboundedTimes (S : Set ℕ) : Prop := 0 ∉ S ∧ ∀ B, ∃ n ∈ S, B < n

end Witness
