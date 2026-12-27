module
public import Revision.FRank
public import Revision.YTFrame

/-! Finite compact towers with a specified projection at every successor, not just an abstract factor of a compact skew product. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace


open Drive Hull

def OverHeight : ℕ → Process → Prop
  | 0,Y => Subsingleton Y.Y
  | n+1,Y => ∃ Z, OverHeight n Z ∧ Z.Ergodic ∧
      ∃ p : Levels.Factor Y Z, BasedStep (Z:=Z) (Y:=Y) p.π

theorem OverHeight.skew {n : ℕ} {Y : Process} (h : OverHeight n Y) : SkewHeight n Y := by
  induction n generalizing Y with
  | zero => exact h
  | succ n ih =>
    obtain ⟨Z,hz,he,p,K,m,c,g,t,M,b,ν,u,v,w,a,r,_⟩ := h
    exact ⟨Z,ih hz,he,K,m,c,g,t,M,b,ν,u,v,w,a,⟨r⟩⟩

theorem over_height {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : System X} {μ : ProbabilityMeasure X}
    (hr : RankLE n T) (ht : T.Minimal) (he : T.ErgodicLaw μ) :
    OverHeight n (measured he.1) := by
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
    exact ⟨measured h.1,ih hs (a.factor.minimal ht) h,pair_ergodic h,
      ⟨π,⟨hp.measurable,rfl⟩,fun j => ae_of_all _ (hc j)⟩,a.based_step ht he⟩



end Katznelson.Lifting
end
