module
public import Revision.XIJChain
public import Revision.XRSpectrum

/-! Every minimal topologically distal system with an ergodic law is in the generated-join class in Theorem C. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace


open Hull Drive

theorem joined_of_distal {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] {T : System X}
    (hd : Distal T) (h : T.Minimal) {μ : ProbabilityMeasure X} (he : T.ErgodicLaw μ) :
    JoinedTower (measured he.1) := by
  let _ := metrizableSpaceMetric X
  have : Fact (Distal T) := ⟨hd⟩
  obtain ⟨A,_,ha⟩ := zorn_ge_nonempty₀ {B : Kin T | B.Joined}
    (fun c hs hc b hb =>
      ⟨Kin.meet c,Kin.joined_meet h c hs hc ⟨b,hb⟩,fun B hB => Kin.small ⟨B,hB⟩⟩)
    (Kin.all T) Kin.joined_start
  have hi := A.joined_last h ha
  let _ := A.haus h
  let : MeasurableSpace A.Out := borel _
  let : BorelSpace A.Out := ⟨rfl⟩
  have hs : A.Joined := ha.1
  have hh := hs _ (A.factor.ergodic he)
  refine Ordered.generated_tower (Y:=fun _ => A.Out) (S:=fun _ => A.run)
    (fun _ => A.factor) he (fun _ => hh) ?_ ?_
  · intro i j
    exact ⟨0,⟨id,measurable_id,fun _ => rfl⟩,id,measurable_id,fun _ => rfl⟩
  intro K L _ _ hkl
  exact ⟨0,fun x hx y hy hh => Set.disjoint_left.mp hkl hx (hi hh ▸ hy)⟩




end Katznelson.Lifting
end
