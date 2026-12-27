module
public import Revision.YTKin

/-! Every ergodic law on a minimal distal system admits a tower with based covers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Hull Drive

theorem based_of_distal {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] {T : System X}
    (hd : Distal T) (h : T.Minimal) {μ : ProbabilityMeasure X} (he : T.ErgodicLaw μ) :
    BasedTower (measured he.1) := by
  let _ := metrizableSpaceMetric X
  have : Fact (Distal T) := ⟨hd⟩
  obtain ⟨A,_,ha⟩ := zorn_ge_nonempty₀ {B : Kin T | B.Based}
    (fun c hs hc b hb =>
      ⟨Kin.meet c,Kin.based_meet h c hs hc ⟨b,hb⟩,fun B hB => Kin.small ⟨B,hB⟩⟩)
    (Kin.all T) Kin.based_start
  have hi := A.based_last h ha
  let _ := A.haus h
  let : MeasurableSpace A.Out := borel _
  let : BorelSpace A.Out := ⟨rfl⟩
  have hs : A.Based := ha.1
  have hh := hs _ (A.factor.ergodic he)
  refine .limit (fun _ : ℕ => _) (fun _ => hh) (approximation
    (Y:=fun _ => A.Out) (S:=fun _ => A.run) (fun _ => A.factor) he ?_)
  intro K L _ _ hkl
  exact ⟨0,fun x hx y hy hh => Set.disjoint_left.mp hkl hx (hi hh ▸ hy)⟩


end Katznelson.Lifting
end
