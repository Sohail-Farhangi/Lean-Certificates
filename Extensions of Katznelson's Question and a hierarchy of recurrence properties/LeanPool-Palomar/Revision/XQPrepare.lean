module
public import Revision.XQTop

/-! Solve nonlinear targets first, requiring only factor-neighborhood control at the linear speeds. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

variable {X : Type} [MetricSpace X] {T : System X} {V : Pol → Set X} {W A : Set X}
    {F P : Finset Pol} {k : ℤ} {b : Pol} {x : X}

def patch (T : System X) (F : Finset Pol) (k : ℤ) (V : Pol → Set X) :=
  V 0 ∩ {w | ∀ p ∈ above F 1, T (p.eval k) w ∈ V p}

theorem patch_open (hr : Ready T F 0 V W x) : IsOpen (patch T F k V) := by
  apply hr.base.inter
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun p hp => (hr.opens p (upper.mp hp).1).preimage (T.cont _)

variable [CompactSpace X] [Fact (Distal T)]
theorem preliminary (hm : T.Minimal) (h : Proper F) (hr : Ready T F 0 V W x)
    (hp : Center P) (ih : Rich T (above F 1) 0) :
    ∃ k y, y ∈ patch T F k V ∧ y ∈ band T P {(0,k)} W ∧
      ∀ p ∈ F, T (p.eval k) y ∈ nearSet T (V p) := by
  let Z := W ∩ {y | ∀ p ∈ F, y ∈ nearSet T (V p)}
  have hz : Region T Z := (Region.mk hr.zone hr.ambient).inter
    (Region.all F (fun p => nearSet T (V p)) fun p hi =>
      ⟨near_open hm (hr.opens _ hi),whole_near _⟩)
  have h' : Ready T (above F 1) 0 V Z x :=
    ⟨hr.base,fun p a => hr.opens _ (upper.mp a).1,hr.init,
      fun p a => hr.common _ (upper.mp a).1,hz.op,hz.full,
      ⟨hr.seed,hr.common⟩,fun p a => hr.low p (upper.mp a).1⟩
  have hp' : Center (P ∪ F) := by
    intro p a
    exact (Finset.mem_union.mp a).elim (hp _) (h.1 _)
  obtain ⟨k,_,y,⟨hy,hy'⟩,hv,hw⟩ := ih _ _ _ h' _ hp' 0
  refine ⟨k,y,⟨hy,hv⟩,⟨hy'.1,?_⟩,fun p a => (hw _ (Finset.mem_union_right _ a)).2 _ a⟩
  intro a ha p he
  obtain rfl := Finset.mem_singleton.mp ha
  exact (hw _ (Finset.mem_union_left _ he)).1


end Katznelson.Progression
end
