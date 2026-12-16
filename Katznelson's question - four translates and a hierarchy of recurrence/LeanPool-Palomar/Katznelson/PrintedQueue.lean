module
public import Katznelson.ExampleFour

/-! Making precisely m record-bearing ranks for each length-m word, leaving all other positions unused. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Finset


open Routing
variable {S : Set Profile}

/-- Stage m+1, word j. Two initial unused batches ensure the first
physical high rank is strictly larger than the number of roles. -/
def slot (S : Set Profile) (m : ℕ) (j : Fin (countAt S (m+1))) :=
  initial S m + j.val + 2

theorem fits_slot (hn : S.Nonempty) (m : ℕ) (j : Fin (countAt S (m+1))) :
    m+1 < slot S m j ∧ m+1 < start (slot S m j) := by
  have h : m ≤ initial S m := (advance hn).id_le m
  have ht := reach (slot S m j)
  unfold slot at *
  omega

def OrderedSlots (P : Plan S) : Prop :=
  ∀ m (j : Fin (countAt S (m+1))), P.p (slot S m j) = extend (enumerate S (m+1) j).val

theorem ordered_slots (hn : S.Nonempty) (hz : ZeroFill S) :
    ∃ P : Plan S, OrderedSlots P := by
  obtain ⟨P,hP⟩ := printed hn hz
  refine ⟨⟨fun n => P.p (n-2),fun n => P.inside _,?_⟩,?_⟩
  · intro m z h
    obtain ⟨n,hn',hv⟩ := P.visits m z h
    exact ⟨n+2,by omega,by simpa using hv⟩
  · intro m j
    change P.p (initial S m + j.val + 2 - 2) = _
    rw [Nat.add_sub_cancel,hP]

theorem test_at_slot {P : Plan S} (ho : OrderedSlots P) (m : ℕ)
    (p : Profile) (hp : p ∈ S) :
    ∃ j : Fin (countAt S (m+1)), ∀ i < m+1, P.p (slot S m j) (ask i) = p (ask i) := by
  let w : words S (m+1) := ⟨prefixWord (m+1) p,⟨p,hp,rfl⟩⟩
  let j := (enumerate S (m+1)).symm w
  have hv : enumerate S (m+1) j = w := (enumerate S _).apply_symm_apply _
  refine ⟨j,fun i hi => ?_⟩
  rw [ho,hv,extend,dite_eq_left (show ask i < m+1 by have := ask_le i; omega)]
  rfl

end Katznelson.Examples
end
