module
public import Revision.XQSubtract

/-! The PET weight drops for every finite set of shifts after removing a term of minimum degree. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

theorem reduction {M : Multiset Badge} (h : Proper F) (hc : Covers M F)
    (hb : b ∈ F) (he : ∀ p ∈ F, b.natDegree ≤ p.natDegree) (D : Finset ℤ) :
    ∃ N : Multiset Badge, Multiset.IsDershowitzMannaLT (weightOf N) (weightOf M) ∧
      Covers N (chop F D b) := by
  let N := M.erase (label b)
  let Q := (chop F D b).filter fun r => r.natDegree < b.natDegree
  refine ⟨N.map (transport b) + Q.val.map label,?_,?_⟩
  · have hh := pay b N Q (fun p hp => (Finset.mem_filter.mp hp).2)
    rwa [show label b ::ₘ N = M from Multiset.cons_erase (hc _ hb)] at hh
  intro r hr
  rw [Multiset.mem_add]
  by_cases hu : r.natDegree < b.natDegree
  · exact Or.inr (Multiset.mem_map.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,hu⟩,rfl⟩)
  obtain ⟨hn,p,hp,a,_,rfl⟩ := chop_mem.mp hr
  have hv : b.natDegree ≤ (bend p a).natDegree := by rw [bend_degree]; exact he _ hp
  have hv' := le_of_not_gt hu
  have ht : label (bend p a) ∈ N := (Multiset.mem_erase_of_ne (distinct_label hv hv' hn)).mpr (by rw [bend_label (nonconstant h hp)]; exact hc _ hp)
  exact Or.inl (Multiset.mem_map.mpr ⟨_,ht,(subtract_label hv hv').symm⟩)


end Katznelson.Progression
end
