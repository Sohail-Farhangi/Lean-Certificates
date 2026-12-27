module
public import Revision.RRefine

/-! Make countably many closed tests, then pick a point in the decreasing intersection. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {X Y Z : Type} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace Z]

theorem Field.select (F : Field X Z) (D : ℕ → Set X) (hd : ∀ n, IsClosed (D n)) :
    ∃ f : Z → X, (∀ z, f z ∈ F.C z) ∧ ∀ n, MeasurableSet (f ⁻¹' D n) := by
  classical
  let V : ℕ → Field X Z := Nat.rec F (fun n W => W.cut (D n) (hd n))
  have step (n : ℕ) (z : Z) : (V (n+1)).C z =
      if ((V n).C z ∩ D n).Nonempty then (V n).C z ∩ D n else (V n).C z := by
    rfl
  have h (z : Z) : ∃ x, ∀ n, x ∈ (V n).C z := by
    have hm (n : ℕ) : (V (n+1)).C z ⊆ (V n).C z := by
      rw [step]
      split
      · exact Set.inter_subset_left
      · exact Set.Subset.rfl
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (V n).C z) hm (fun n => (V n).nonempty z) ((V 0).closed z).isCompact
        (fun n => (V n).closed z)
    exact ⟨x,Set.mem_iInter.mp hx⟩
  choose f hf using h
  refine ⟨f,fun z => hf z 0,fun n => ?_⟩
  convert (V n).hit (D n) (hd n) using 1
  ext z
  refine ⟨fun hz => ⟨_,hf z n,hz⟩,fun hz => ?_⟩
  have hh := hf z (n+1)
  change ((V n).C z ∩ D n).Nonempty at hz
  rw [step,ite_eq_left hz] at hh
  exact hh.2

end Reduction

end Katznelson.Lifting
end
