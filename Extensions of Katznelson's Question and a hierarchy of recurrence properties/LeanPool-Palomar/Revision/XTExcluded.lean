module
public import Revision.XTBad
public import Revision.JResults

/-! The irrational example is outside the admissible ideal. This also checks that the positive theorem does not include the bad time function by an alternate formula. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Times
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial Averaging Drive
open Averaging.Positive
theorem excluded {α : ℝ} (h : Irrational α) : ¬Admissible (bad α) := by
  intro ha
  let : TopologicalSpace (ZMod 2) := ⊥
  let : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  obtain ⟨S,_,_,ht,_⟩ := Lifting.theoremC
  obtain ⟨n,_,hn,x,hx,hr⟩ := ht (cycle 2) (cycle_minimal _) (cycle_distal _) {0}
    (isOpen_discrete _) (Set.singleton_nonempty _) 1 (fun _ => bad α) (fun _ => ha) 0
  exact Set.notMem_empty x (misses h (n:=n) (by omega) ▸
    (show x ∈ ({0} : Set (ZMod 2)) ∩ (cycle 2 (bad α n)) ⁻¹' {0} from ⟨hx,hr 0⟩))


end Katznelson.Lifting.Times
end
