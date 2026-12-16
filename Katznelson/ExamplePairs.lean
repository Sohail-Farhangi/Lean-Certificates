module
public import Katznelson.ExampleIndices

/-! The record pairings described in Section 14. The statements take their parameters in the manuscript's one-based indexing. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Finset

open Routing

theorem seconds {D : Archive} (hq : D.question = ask) {a b : Record}
    (ha : a ∈ D.records) (hb : b ∈ D.records) (hd : a.bit ≠ b.bit)
    (hi : a.first + 1 = 2) (hl : a.last + 1 < 6) (hj : b.first + 1 = 6) :
    D.Compatible a b ∧ (a.d - b.d).natAbs ∈ D.forbidden := by
  have h : D.Compatible a b := by
    refine ⟨ha,hb,by omega,?_,hd⟩
    rw [hq,show a.first = 1 by omega,show b.first = 5 by omega]
    exact first_eight.2.1.trans first_eight.2.2.2.2.2.1.symm
  exact ⟨h,a,b,h,rfl⟩

theorem thirds {D : Archive} (hq : D.question = ask) {a b : Record}
    (hi : a.first+1 = 3) (hj : b.first+1 = 6) : ¬ D.Compatible a b := by
  intro hc
  have he := hc.2.2.2.1
  rw [hq,show a.first = 2 by omega,show b.first = 5 by omega,
    first_eight.2.2.1,first_eight.2.2.2.2.2.1] at he
  contradiction

end Katznelson.Examples
end
