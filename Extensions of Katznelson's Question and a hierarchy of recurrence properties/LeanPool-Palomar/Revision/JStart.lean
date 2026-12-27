module
public import Revision.JShown
public import Revision.JChain

/-! The total relation and the exclusion of nontrivial minimal reachable relations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
  [Fact (Drive.Distal T)]
namespace Kin
variable (A : Kin T)

open MeasureTheory Lifting

omit [CompactSpace X] [Fact (Drive.Distal T)] in
theorem start : (all T).Shown := by
  intro _ _ μ he
  apply SkewTower.point
  change Subsingleton (all T).Out
  constructor
  intro x y
  obtain ⟨u,rfl⟩ := (all T).onto x
  obtain ⟨v,rfl⟩ := (all T).onto y
  exact ((all T).same _ _).mpr trivial

theorem last (h : T.Minimal) (hm : Minimal Shown A) : Injective A.send := by
  intro x y he
  have hr := (A.same x y).mp he
  by_contra hn
  obtain ⟨D⟩ := A.device h hr hn
  let g := D.result h
  have hl : g.fine ≤ A := fun _ _ hh => hh.1
  have hh := hm.2 (A.next h hm.1 g) hl
  obtain ⟨u,v,h1,h2⟩ := g.sep
  exact h2.ne' (hh u v h1).2

end Kin

end Katznelson.Hull
end
