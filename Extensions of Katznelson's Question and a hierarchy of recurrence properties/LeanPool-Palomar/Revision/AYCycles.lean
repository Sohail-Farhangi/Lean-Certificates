module
public import Revision.ACycle
public import Revision.AYCount

/-! Necessity of joint intersectivity uses the whole family on one finite cycle at a time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight
namespace Positive
open Drive

def Works (S : Set ℕ) (F : List Poly) :=
  ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] (T : System Y),
    T.Minimal → Distal T → ∀ U, IsOpen U → U.Nonempty → ∀ L : ℕ,
    ∃ n ∈ S, L < n ∧ ∃ x ∈ U, ∀ p ∈ F, T (p.eval n) x ∈ U

theorem necessary {S : Set ℕ} {F : List Poly} (h : Works S F) : JointRoot F := by
  intro m hm
  let : NeZero m := ⟨hm.ne'⟩
  let : TopologicalSpace (ZMod m) := ⊥
  let : DiscreteTopology (ZMod m) := ⟨rfl⟩
  obtain ⟨n,_,_,x,hx,ht⟩ := h (cycle m) (cycle_minimal m) (cycle_distal m)
    {0} (isOpen_discrete _) (Set.singleton_nonempty _) 0
  exact ⟨n,fun p hp => cycle_mod m x hx _ (ht p hp)⟩
end Positive

end Katznelson.Lifting.Averaging
end
