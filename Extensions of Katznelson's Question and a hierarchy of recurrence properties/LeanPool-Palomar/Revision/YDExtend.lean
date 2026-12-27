module
public import Revision.YDGrow

/-! Simultaneous focusing on every previously possible base point and time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
variable {F : Set Poly} {κ : Type} [Fintype κ] {b : Poly}
theorem extend (hf : F.Finite)
    (ih : ∀ D, Set.Finite D → Uniform (derived F D b)) {m : ℕ}
    (hm : Ball F κ m) : Ball F κ (m+1) := by
  classical
  obtain ⟨D,N,hD,hN,hw⟩ := hm
  have h : Set.Finite (region F D N) := hD.image2 _ (hf.prod (hN.insert 0))
  let _ := h.fintype
  obtain ⟨E,M,hE,hM,he⟩ := ih (labels N) ((hN.insert 0).image _) (↥(region F D N) → κ)
  let L := Set.image2 (· + ·) E D
  have hL : L.Finite := hE.image2 _ hD
  refine ⟨L ∪ Set.image2 (fun x n => x-d b n) L M,times N M,
    hL.union (hL.image2 _ hM),hN.union ((hN.insert 0).image2 _ hM),fun c => ?_⟩
  obtain ⟨y,hy,n,hn,hr⟩ := he (paint c (region F D N))
  obtain ⟨x,hx,ha⟩ := hw (fun z => c (y+z))
  have hs : y+x ∈ L := ⟨_,hy,_,hx,rfl⟩
  have early (hh : ∃ k ∈ N, Winner F (fun z => c (y+z)) x k) :
      ∃ k ∈ times N M, Winner F c (y+x) k := by
    obtain ⟨k,hk,hp,hq⟩ := hh
    exact ⟨k,Or.inl hk,hp,fun p hp => by rw [add_assoc]; exact hq p hp⟩
  rcases ha with ha | ⟨s,hc,ha⟩
  · exact ⟨_,Or.inl hs,Or.inl (early ha)⟩
  by_cases h' : c (y+x) ∈ s
  · exact ⟨_,Or.inl hs,Or.inl (early (wins ha h'))⟩
  exact ⟨y+x-d b n,Or.inr ⟨_,hs,_,hn,rfl⟩,
    Or.inr ⟨_,(Finset.card_insert_of_notMem h').trans (by rw [hc]),grow hr hx hn ha⟩⟩

end Katznelson.Lifting.Averaging.FinitePattern
end
