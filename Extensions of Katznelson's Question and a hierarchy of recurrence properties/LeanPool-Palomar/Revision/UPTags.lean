module
public import Revision.UPLevel

/-! Finite sets of bounded rows admit a multiset of bounding tags, with an explicit weight drop. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace PET
variable {A : Register}

def Valid (M : Multiset (Tag A)) := ∀ u ∈ M, A.Below (u.1+1) u.2

theorem flex {F : Set A.Row} (hf : F.Finite) (k : ℕ)
    (h : ∀ r ∈ F, A.Below k r) :
    ∃ M : Multiset (Tag A), Valid M ∧ Covered M F ∧ ∀ x ∈ M, x.1 < k := by
  classical
  cases k with
  | zero =>
    exact ⟨0,fun u hu => by simp at hu,fun r hr =>
      Or.inl (funext fun i => funext fun j => h _ hr i j (Nat.zero_le _)),
      fun u hu => by simp at hu⟩
  | succ k =>
    refine ⟨hf.toFinset.val.map (fun r => (k,r)),?_,?_,?_⟩
    · intro u hu
      obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hu
      exact h _ (hf.mem_toFinset.mp hr)
    · intro r hr
      refine Or.inr ⟨(k,r),Multiset.mem_map.mpr ⟨r,hf.mem_toFinset.mpr hr,rfl⟩,
        h _ hr,?_⟩
      change A.Below k (r-r)
      rw [sub_self]
      exact fun _ _ _ => rfl
    intro u hu
    obtain ⟨r,_,rfl⟩ := Multiset.mem_map.mp hu
    exact Nat.lt_succ_self _

theorem minimum {M : Multiset (Tag A)} (hm : M ≠ 0) :
    ∃ (v : Tag A) (N : Multiset (Tag A)), M = v ::ₘ N ∧ ∀ u ∈ N, v.1 ≤ u.1 := by
  classical
  have hn : M.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hm
    exact ⟨x,Multiset.mem_toFinset.mpr hx⟩
  obtain ⟨v,hv,hh⟩ := Finset.exists_min_image M.toFinset Prod.fst hn
  exact ⟨v,M.erase v,(Multiset.cons_erase (Multiset.mem_toFinset.mp hv)).symm,
    fun u hu => hh _ (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hu))⟩

def degrees (M : Multiset (Tag A)) := M.map Prod.fst
def reduceBy (v : Tag A) (N : Multiset (Tag A)) :=
  N.map (fun u => (u.1,u.2 - v.2))

theorem lt_step (v : Tag A) (N P : Multiset (Tag A)) (hp : ∀ x ∈ P, x.1 < v.1) :
    Multiset.IsDershowitzMannaLT (degrees (reduceBy v N + P)) (degrees (v ::ₘ N)) := by
  refine ⟨degrees N,degrees P,{v.1},by simp,?_,?_,?_⟩
  · simp [degrees,reduceBy,Multiset.map_map]
  · simp [degrees,add_comm]
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hx
  exact ⟨v.1,by simp,hp _ hu⟩


end PET

end RegisterAction

end Katznelson.Lifting
end
