module
public import Katznelson.PrintedQueue
public import Katznelson.RouteDiagram

/-! Only the designated high ranks contribute records. Absolute differences are taken over the full sequence of batches. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Finset


open Routing
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) (D : ℕ → ℕ)

/-- A role is active exactly when it belongs to the stated prefix length. -/
def active (S : Set Profile) (n i : ℕ) : Prop :=
  ∃ m, ∃ j : Fin (countAt S (m+1)), n = slot S m j ∧ i < m+1

def retained : Archive :=
  ⟨ask,{a | ∃ r : Hop P A, active S r.n r.i ∧ r.record h D = a}⟩

theorem subset_forbidden :
    (retained P h D).forbidden ⊆ (archive P h D).forbidden := by
  rintro d ⟨a,b,⟨⟨r,_,hr⟩,⟨s,_,hs⟩,hd,hk,hb⟩,he⟩
  exact ⟨a,b,⟨⟨r,hr⟩,⟨s,hs⟩,hd,hk,hb⟩,he⟩

theorem retained_available (ho : OrderedSlots P) (p : Profile) (hp : p ∈ S) :
    Available (retained P h D) D η p := by
  intro m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨j,hp'⟩ := test_at_slot ho k p hp
  let n := slot S k j
  have hn : k+1 ≤ n := (fits_slot ⟨p,hp⟩ k j).1.le
  refine ⟨{ A := Highs A (k+1) n
            B := Lows P A (k+1) n
            high := fun i => (A (start n+i.val)).C.G
            aux := fun i => side P A n i.val
            label := table P h D
            size := enough P A h hn
            thin := fun i => ratio P A n i.val
            realize := ?_ }⟩
  intro x v i y w e a
  let r : Hop P A := ⟨n,i.val,i.isLt.trans_le hn,x i,y,v i,w,e,a⟩
  refine ⟨r.record h D,⟨r,⟨k,j,rfl,i.isLt⟩,rfl⟩,rfl,hp' _ i.isLt,?_⟩
  rw [one_term]
  exact lag P h D r

end Katznelson.Examples
end
