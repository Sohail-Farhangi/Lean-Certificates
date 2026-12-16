module
public import Katznelson.RouteHop

/-! Exact simultaneous realization for all finite diagrams, including the arbitrary prescribed profile and every update in its labelled graph. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Function
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) (D : ℕ → ℕ)
    {m n : ℕ}

def term (n i : ℕ) (x : (A (start n+i)).C.X) (v : Label P A n i) : ℤ :=
  D i * base i (P.p n (ask i)) v.1 +
    D (start n+i) * ((V (start n+i):ℤ) * (h.dial (start n+i)).code (packet P A x v))

def table (x : Tuple (Highs A m n)) (v : Tuple (Lows P A m n)) : ℤ :=
  ∑ i : Fin m, term P h D n i.val (x i) (v i)

theorem one_term (x : Tuple (Highs A m n)) (v : Tuple (Lows P A m n)) (j : Fin m)
    (y : Highs A m n j) (w : Lows P A m n j) :
    table P h D (update x j y) (update v j w) - table P h D x v =
    term P h D n j.val y w - term P h D n j.val (x j) (v j) := by
  unfold table
  rw [← sum_sub_distrib,sum_eq_single j]
  · rw [update_self,update_self]
  · intro i _ hi
    rw [update_of_ne hi,update_of_ne hi,sub_self]
  simp

theorem lag (r : Hop P A) :
    (r.record h D).d = D r.i +
      (term P h D r.n r.i r.y r.w - term P h D r.n r.i r.x r.v) := by
  simp only [Hop.record,Hop.low,shift,Hop.high,Hop.l,Hop.a,Hop.src,Hop.dst,term]
  ring

theorem available (p : Profile) (hp : p ∈ S) : Available (archive P h D) D η p := by
  intro m _
  obtain ⟨n,hn,hp'⟩ := P.visits m p hp
  refine ⟨{ A := Highs A m n
            B := Lows P A m n
            high := fun i => (A (start n+i.val)).C.G
            aux := fun i => side P A n i.val
            label := table P h D
            size := enough P A h hn
            thin := fun i => ratio P A n i.val
            realize := ?_ }⟩
  intro x v i y w e a
  let r : Hop P A := ⟨n,i.val,i.isLt.trans_le hn,x i,y,v i,w,e,a⟩
  refine ⟨r.record h D,⟨r,rfl⟩,rfl,hp' _ i.isLt,?_⟩
  rw [one_term]
  exact lag P h D r

end Katznelson.Routing
end
