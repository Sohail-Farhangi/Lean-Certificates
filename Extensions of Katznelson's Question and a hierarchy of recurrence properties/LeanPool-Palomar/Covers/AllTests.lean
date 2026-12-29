module
public import Covers.Labels

/-! Simultaneous availability, including all restrictions and all finite prefixes. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Switches Routing
open scoped ENNReal

open Function
variable {r : Specs} {S : Set Profile} {P : Plan S} {A : Factory r}

namespace Labels
variable (h : Labels P A) {m n : ℕ}

def table (x : Tuple (TopAt A m n)) (v : Tuple (BaseAt P A m n)) : ℤ :=
  ∑ i : Fin m, h.V n i.val (x i) (v i)

theorem one_term (x : Tuple (TopAt A m n)) (v : Tuple (BaseAt P A m n)) (j : Fin m)
    (y : TopAt A m n j) (w : BaseAt P A m n j) :
    h.table (update x j y) (update v j w) - h.table x v =
    h.V n j.val y w - h.V n j.val (x j) (v j) := by
  unfold table
  rw [← sum_sub_distrib,sum_eq_single j]
  · rw [update_self,update_self]
  · intro i _ hi
    rw [update_of_ne hi,update_of_ne hi,sub_self]
  simp


theorem all_tests (hh : Supplied A) (p : Profile) (hp : p ∈ S) :
    Eleven.Available h.log h.L η p := by
  intro m _
  obtain ⟨n,hn,hp'⟩ := P.visits m p hp
  refine ⟨{ A := TopAt A m n
            B := BaseAt P A m n
            high := fun i => (A (start n+i.val)).C.G
            aux := fun u i => link P A n i.val u
            label := h.table
            size := needed P A hh hn
            thin := fun _ _ => density _ _ _ _ _
            realize := ?_ }⟩
  intro u x v i y w e a
  let s : Jump P A := ⟨u,n,i.val,i.isLt.trans_le hn,x i,y,v i,w,e,a⟩
  refine ⟨h.record s,⟨s,rfl,rfl⟩,rfl,hp' _ i.isLt,?_⟩
  rw [one_term]; rfl

end Labels

end Katznelson.Gears
end
