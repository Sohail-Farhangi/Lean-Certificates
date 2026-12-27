module
public import Revision.XQPrepare
public import Revision.XQGate

/-! The second target family has matching projected neighborhoods and is constant strictly below the maximal degree. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

variable {X : Type} [MetricSpace X] {T : System X} {V : Pol → Set X} {W A : Set X}
    {F P : Finset Pol} {k : ℤ} {b : Pol} {x : X}

variable [CompactSpace X] [Fact (Distal T)]
theorem gate_ready (hr : Ready T F 0 V W x) (hb : 1 < b.natDegree) {y : X}
    (hy : y ∈ patch T F k V) (hw : y ∈ band T P {(0,k)} W)
    (hc : ∀ p ∈ F, T (p.eval k) y ∈ nearSet T (V p)) :
    Ready T (chop (insert 0 F) {k} (bend b k)) (b.natDegree-1)
      (gate T F k b V (patch T F k V)) (band T P {(0,k)} W) y := by
  have hz := band_open (Region.mk hr.zone hr.ambient) P {(0,k)}
  refine ⟨?_,?_,?_,?_,hz.op,hz.full,hw,?_⟩
  · rw [gate_home hb]; exact patch_open hr
  · intro q _
    rw [gate]
    split
    next h => exact (hr.opens _ (lower.mp h).1).preimage (T.cont _)
    exact patch_open hr
  · rwa [gate_home hb]
  · intro q _
    rw [gate]
    split
    next h => exact near_time _ (hc _ (lower.mp h).1)
    exact near_self hy
  intro q _ hq
  rw [gate_low hb hq,gate_home hb]


end Katznelson.Progression
end
