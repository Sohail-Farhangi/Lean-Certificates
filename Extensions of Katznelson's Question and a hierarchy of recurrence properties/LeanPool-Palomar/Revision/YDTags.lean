module
public import Revision.YDBasic

/-! A multiset of degrees covering a finite polynomial family. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial
namespace FinitePattern
def Valid (M : Multiset Tag) := ∀ u ∈ M, u.2.natDegree ≤ u.1+1

theorem flex {F : Set Poly} (hf : F.Finite) (k : ℕ)
    (h : ∀ r ∈ F, r.natDegree ≤ k) :
    ∃ M : Multiset Tag, Valid M ∧ Covered M F ∧ ∀ x ∈ M, x.1 < k := by
  classical
  cases k with
  | zero => exact ⟨0,by simp [Valid],fun r hr => Or.inl (Nat.eq_zero_of_le_zero (h r hr)),
      by simp⟩
  | succ k =>
    refine ⟨hf.toFinset.val.map (fun r => (k,r)),?_,?_,?_⟩
    · intro u hu
      obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hu
      exact h _ (hf.mem_toFinset.mp hr)
    · intro r hr
      refine Or.inr ⟨(k,r),Multiset.mem_map.mpr ⟨r,hf.mem_toFinset.mpr hr,rfl⟩,
        h _ hr,?_⟩
      change (r-r).natDegree ≤ k
      simp
    intro u hu
    obtain ⟨r,_,rfl⟩ := Multiset.mem_map.mp hu
    exact Nat.lt_succ_self _

theorem minimum {M : Multiset Tag} (hm : M ≠ 0) :
    ∃ (v : Tag) (N : Multiset Tag), M = v ::ₘ N ∧ ∀ u ∈ N, v.1 ≤ u.1 := by
  classical
  have hn : M.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hm
    exact ⟨x,Multiset.mem_toFinset.mpr hx⟩
  obtain ⟨v,hv,hh⟩ := Finset.exists_min_image M.toFinset Prod.fst hn
  exact ⟨v,M.erase v,(Multiset.cons_erase (Multiset.mem_toFinset.mp hv)).symm,
    fun u hu => hh _ (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hu))⟩

def degrees (M : Multiset Tag) := M.map Prod.fst
def reduceBy (v : Tag) (N : Multiset Tag) :=
  N.map (fun u => (u.1,u.2 - v.2))

theorem lt_step (v : Tag) (N P : Multiset Tag) (hp : ∀ x ∈ P, x.1 < v.1) :
    Multiset.IsDershowitzMannaLT (degrees (reduceBy v N + P)) (degrees (v ::ₘ N)) := by
  refine ⟨degrees N,degrees P,{v.1},by simp,?_,?_,?_⟩
  · simp [degrees,reduceBy,Multiset.map_map]
  · simp [degrees,add_comm]
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hx
  exact ⟨v.1,by simp,hp _ hu⟩



end FinitePattern

end Katznelson.Lifting.Averaging
end
