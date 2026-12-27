module
public import Revision.AGroup

/-! The limits over the nested windows form a closed subgroup of every finite torus. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {V : Times} (h : Windows V) {d : Type} (x : d → Torus)

def pool (V : Times) (x : d → Torus) : Set (d → Torus) :=
  ⋂ i, closure ((fun a : ℤ => a • x) '' V i)

theorem pool_closed : IsClosed (pool V x) := isClosed_iInter fun _ => isClosed_closure

include h in
theorem pool_has : (pool V x).Nonempty := by
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun i => closure_mono (Set.image_mono (h.anti (Nat.le_succ i)))) (fun i => ?_)
    isClosed_closure.isCompact (fun i => isClosed_closure)
  exact (Set.Nonempty.image _ (h.inhabited i)).mono subset_closure

open scoped Pointwise
include h in
theorem pool_add : pool V x + pool V x ⊆ pool V x := by
  rintro _ ⟨u,hu,v,hv,rfl⟩
  apply Set.mem_iInter.mpr
  intro i
  have hadd {A B : Set (d → Torus)} (ha : u ∈ closure A) (hb : v ∈ closure B) :
      u + v ∈ closure (A+B) := by
    refine closure_minimal (s:=A) (t:={a | a+v ∈ closure (A+B)}) ?_
      (isClosed_closure.preimage (continuous_id.add continuous_const)) ha
    intro a ha'
    exact closure_minimal (s:=B) (t:={b | a+b ∈ closure (A+B)})
      (fun b hb' => subset_closure ⟨a,ha',b,hb',rfl⟩)
      (isClosed_closure.preimage (continuous_const.add continuous_id)) hb
  refine closure_mono ?_ (hadd (Set.mem_iInter.mp hu (i+1)) (Set.mem_iInter.mp hv (i+1)))
  rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  exact ⟨_,h.plus i _ ha _ hb,add_smul _ _ _⟩

def poolGroup (h : Windows V) (x : d → Torus) : AddSubgroup (d → Torus) where
  carrier := pool V x
  zero_mem' := (compact_group_of_add (pool_closed x) (pool_has h x) (pool_add h x)).1
  add_mem' ha hb := pool_add h x ⟨_,ha,_,hb,rfl⟩
  neg_mem' := fun ha =>
    (compact_group_of_add (pool_closed x) (pool_has h x) (pool_add h x)).2 _ ha

end Katznelson.Lifting.Averaging
end
