module
public import Katznelson.ExampleFour
public import Katznelson.TheoremB
public import Katznelson.ExampleFinite

/-! Connecting the lexicographic stage table to the proof, not merely counting its entries. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Finset

open Routing
variable {S : Set Profile}

def distances (P : Plan S) :=
  (archive P schedule ((Refresh.layout assemble).deck.D assemble)).forbidden

theorem arranged (hn : S.Nonempty) (hc : IsClosed S) (hz : ZeroFill S) :
    ∃ P : Plan S, InOrder P ∧ Prescribes (distances P) S := by
  obtain ⟨P,ho⟩ := printed hn hz
  exact ⟨P,ho,Layout.conclude P (Refresh.layout assemble) schedule hc
    (Refresh.moments P schedule)⟩

/-- The examples of Section 20 use the actual records from the ordered plans. -/
theorem separating_sets (n : ℕ) :
    (∃ P : Plan (finiteProfiles n), InOrder P ∧ Prescribes (distances P) (finiteProfiles n)) ∧
    (∃ P : Plan limitProfiles, InOrder P ∧ Prescribes (distances P) limitProfiles) ∧
    (∃ P : Plan Set.univ, InOrder P ∧ Prescribes (distances P) Set.univ) :=
  ⟨arranged (Set.range_nonempty _) (Set.finite_range _).isClosed (finite_fill n),
    arranged (Set.range_nonempty _) limit_closed limit_fill,
    arranged Set.univ_nonempty isClosed_univ all_fill⟩

end Katznelson.Examples
end
