module
public import Katznelson.ExampleStage
public import Katznelson.RouteAsk

/-! The actual lexicographic queue is a valid Plan, so its labels may be fed through every subsequent step of the prescription proof. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Finset

open Routing
variable {S : Set Profile}

def InOrder (P : Plan S) : Prop :=
  ∀ m (i : Fin (countAt S (m+1))),
    P.p (initial S m + i.val) = extend (enumerate S (m+1) i).val

theorem printed (hn : S.Nonempty) (hz : ZeroFill S) : ∃ P : Plan S, InOrder P := by
  obtain ⟨p,hp,he⟩ := concatenate hn hz
  refine ⟨⟨p,hp,?_⟩,he⟩
  intro m z h
  let w : words S (m+1) := ⟨prefixWord (m+1) z,⟨z,h,rfl⟩⟩
  let i := (enumerate S (m+1)).symm w
  have hv : enumerate S (m+1) i = w := (enumerate S _).apply_symm_apply _
  refine ⟨initial S m + i.val, (advance hn).id_le m |>.trans (Nat.le_add_right ..), ?_⟩
  intro j hj
  rw [he,hv,extend,dite_eq_left (show ask j < m+1 by have := ask_le j; omega)]
  rfl

theorem unbounded_batches (hn : S.Nonempty) (m : ℕ) (p : Profile) (hp : p ∈ S) :
    ∃ n ≥ m, ∀ P : Plan S, InOrder P → prefixWord (m+1) (P.p n) = prefixWord (m+1) p := by
  let w : words S (m+1) := ⟨prefixWord (m+1) p,⟨p,hp,rfl⟩⟩
  let i := (enumerate S (m+1)).symm w
  have hi : enumerate S (m+1) i = w := (enumerate S _).apply_symm_apply _
  refine ⟨initial S m + i.val,(advance hn).id_le m |>.trans (Nat.le_add_right ..),fun P hP => ?_⟩
  rw [hP m i,hi,read_extend]

end Katznelson.Examples
end
