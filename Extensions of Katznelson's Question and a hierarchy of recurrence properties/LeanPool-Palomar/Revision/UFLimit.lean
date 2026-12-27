module
public import Revision.UFApprox

/-! Countable distal towers and passage to the limit in the measure algebra. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



namespace Levels

theorem lift_limit {Y : Process} {S : Process → Prop}
    {G : Type} [Group G] [TopologicalSpace G] {T d : G}
    (a : Approx Y S) (h : ∀ Z, S Z → Good T Z d) : Good T Y d := by
  intro U hu W hw L A ha F hf hp
  obtain ⟨Z,hz,p,B,hb,hh⟩ := exists_cell a ha (F.ncard + 2)
  obtain ⟨t,ht,hw',hu',hr⟩ := h Z hz U hu W hw L B hb F hf hp
  exact ⟨t,ht,hw',hu',p.lift_part ha hf hh hr⟩

end Levels

inductive DistalTower : Process → Prop where
  | point {Z : Process} (hz : Subsingleton Z.Y) : DistalTower Z
  | step {Z Y : Process} (h : DistalTower Z) (hz : Z.Ergodic) (s : CompactStep Z Y) :
      DistalTower Y
  | limit {Y : Process} {I : Type} [Countable I] (X : I → Process)
      (h : ∀ i, DistalTower (X i)) (a : Levels.Approx Y (fun Z => ∃ i, X i = Z)) :
      DistalTower Y

end Katznelson.Lifting
end
