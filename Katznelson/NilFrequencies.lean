module
public import Katznelson.SharedFrequencies
public import Katznelson.NilLiteral

@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology NilBohr

/-- The same witness as in Theorem A can be required to have uniform
word frequencies common to the entire subshift and chromatic number four. -/
theorem nil_every_sequence :
    ∃ (R : Set ℕ) (Y : Binary), FourWitness R Y ∧ NilReturns R ∧ NilBohrRecurrent R ∧
      ChromaticNumber R 4 ∧
      shared Y ∧ ∀ x : Y.states, UniformWord x.val ∧ GapFour (Ones x.val) ∧
        ∀ r ∈ R, (r : ℤ) ∉ Diff (Ones x.val) := by
  obtain ⟨R,Y,h,hR⟩ := nil_four
  have hs := h.2.2.2
  exact ⟨R,Y,h,nil_geometric hR,hR,h.exactly_four,uniform_over_subshift hs.1,fun x =>
    ⟨Y.uniform_word x,Y.gap x hs.2.1,fun _ hr => Y.avoid_diff x hs.2.2 hr
      (Nat.pos_of_ne_zero (fun e => h.1 (e ▸ hr)))⟩⟩

end Katznelson.Paper
end
