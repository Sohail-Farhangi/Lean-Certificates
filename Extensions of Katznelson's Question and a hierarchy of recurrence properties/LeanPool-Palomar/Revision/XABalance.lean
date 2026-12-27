module
public import Revision.XATest

/-! Transfer a natural multiple between two top-order difference directions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p q : A → B} {d : ℕ}

theorem top_scale (hp : Fits d p) (t : List A) (e : t.length+1 = d)
    (a : A) (m : ℕ) : walk ((m • a)::t) p = m • walk (a::t) p := by
  have ht : Fits (1+t.length) p := by rwa [Nat.add_comm,e]
  rw [walk_cons,walk_cons,inc_nsmul (Fits.reduce t ht)]

theorem balance (hp : Fits d p) (t : List A) (e : t.length+2 = d)
    (a b : A) (m : ℕ) : walk ((m • a)::b::t) p = walk (a::(m • b)::t) p := by
  have swap (x y : A) : walk (x::y::t) p = walk (y::x::t) p := by
    simp only [walk_cons]
    exact inc_swap ..
  rw [top_scale hp (b::t) e,swap a (m • b),top_scale hp (a::t) e,swap a b]


end Katznelson.Additive
end
