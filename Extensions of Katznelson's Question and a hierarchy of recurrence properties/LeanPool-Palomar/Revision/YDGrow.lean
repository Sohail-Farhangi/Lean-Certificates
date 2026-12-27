module
public import Revision.YDFocus

/-! One shift of a smaller family adds a new focused color. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
variable {F : Set Poly} {κ : Type} {c : R → κ} {D : Set R} {N M : Set ℕ}
def times (N M : Set ℕ) := N ∪ Set.image2 (· + ·) (insert 0 N) M
theorem grow {b : Poly} {y x : R} {h : ℕ} {s : Finset κ}
    (hy : Winner (derived F (labels N) b) (paint c (region F D N)) y h)
    (hx : x ∈ D) (hh : h ∈ M) (hs : Focus F (fun z => c (y+z)) x N s)
    [DecidableEq κ] :
    Focus F c (y+x-d b h) (times N M) (insert (c (y+x)) s) := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · refine ⟨0+h,Or.inr ⟨0,Or.inl rfl,h,hh,rfl⟩,by simpa using hy.1,fun p hp ht => ?_⟩
    simpa only [d_zero,add_zero] using preserve hy hx (Set.mem_insert (0:ℕ) N) hp ht
  obtain ⟨n,hn,hn',he⟩ := hs _ ha
  exact ⟨n+h,Or.inr ⟨n,Or.inr hn,_,hh,rfl⟩,by omega,
    fun p hp ht => (preserve hy hx (Or.inr hn) hp ht).trans (he p hp ht)⟩

end Katznelson.Lifting.Averaging.FinitePattern
end
