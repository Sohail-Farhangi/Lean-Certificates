module
public import Revision.XKZAverage
public import Revision.XKZPlace

/-! Select a guard phase at each level by double counting, and pay for the
union of the exceptional sets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

variable {m L : ℕ}

def safe (p B : ℤ) (j : Fin m → Fin L) (x : ℤ) : Prop :=
  ∀ i : Fin m, ¬ unsafeAt B (x / scale p B i.val) (j i)

theorem offsets (p : ℤ) (s : Finset ℤ) (m L : ℕ) (hL : 0 < L) :
    ∃ (j : Fin m → Fin L) (G : Finset ℤ), G ⊆ s ∧
      (s.card - G.card)*L ≤ m*s.card ∧ ∀ x ∈ G, safe p (2*L) j x := by
  choose j hj using fun i : Fin m => choose_offset s (scale p (2*L) i.val) hL
  let E i := s.filter fun x => unsafeAt (2*L) (x / scale p (2*L) i.val) (j i)
  let A := univ.biUnion E
  refine ⟨j,s \ A,sdiff_subset,?_,?_⟩
  · have he : s.card - (s \ A).card ≤ A.card := by
      have := card_le_card (show s ⊆ (s \ A) ∪ A from fun i h => by simp [h])
      have := card_union_le (s \ A) A
      omega
    apply (Nat.mul_le_mul_right L (he.trans card_biUnion_le)).trans
    rw [Finset.sum_mul]
    simpa using sum_le_sum (s:=univ) (fun i _ => hj i)
  · intro x hx i h
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩⟩)

end Katznelson.Correspondence.Kriz
end
