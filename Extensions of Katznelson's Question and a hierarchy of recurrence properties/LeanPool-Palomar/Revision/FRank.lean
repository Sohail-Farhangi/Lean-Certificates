module
public import Revision.FStep
public import Revision.RHeight

/-! Section 14.1: same rank bound on every ergodic law of a minimal finite isometric tower. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Drive

theorem finite_skew {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : System X} {μ : ProbabilityMeasure X}
    (hr : RankLE n T) (ht : T.Minimal) (he : T.ErgodicLaw μ) :
    SkewHeight n (measured he.1) := by
  induction n generalizing X with
  | zero =>
    rw [RankLE] at hr
    exact hr
  | succ n ih =>
    have : Fact (Distal T) := ⟨rank_distal hr⟩
    let _ := metrizableSpaceMetric X
    rw [RankLE] at hr
    obtain ⟨Y,_,_,_,S,π,⟨hp,ho,hc,d,hd⟩,hs⟩ := hr
    let : MeasurableSpace Y := borel Y
    let : BorelSpace Y := ⟨rfl⟩
    obtain ⟨x,_⟩ := (ae_of_all (μ : Measure X) (fun _ => trivial)).exists
    let a : Frames.Data T S := ⟨π,hp,ho,hc,d,hd,x⟩
    have h := a.factor.ergodic he
    exact ⟨measured h.1,ih hs (a.factor.minimal ht) h,pair_ergodic h,a.step ht he⟩

end Katznelson.Lifting
end
