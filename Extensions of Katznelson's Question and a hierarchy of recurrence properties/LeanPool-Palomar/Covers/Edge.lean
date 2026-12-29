module
public import Covers.Links
public import Covers.Identify

/-! Records retain the test index and the physical band, not just the endpoints. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Switches Routing
open scoped ENNReal

variable {r : Specs} {S : Set Profile} {P : Plan S} {A : Factory r}

structure Jump (P : Plan S) (A : Factory r) where
  u : ℕ
  n : ℕ
  i : ℕ
  lt : i < n
  x : (A (start n+i)).C.X
  y : (A (start n+i)).C.X
  v : LabelAt P A n i
  w : LabelAt P A n i
  edge : (A (start n+i)).C.G x y
  arc : link P A n i u v w

namespace Jump
variable (s : Jump P A)
abbrev l := start s.n+s.i
abbrev bit := P.p s.n (ask s.i)
theorem before : s.i < s.l := by
  have := s.lt
  have := reach s.n
  unfold l; omega

def b : Fin (width s.i) := pick s.i s.u s.arc.choose.2.1

theorem id_block (hu : s.u ≤ s.i) : block s.b = s.u := block_pick hu _

theorem shift (z : Active P s.n s.i) :
    ∃ v, s.w.2 z = s.v.2 z + stride P A s.n s.i z s.b v := by
  refine ⟨s.arc.choose.2.2 z,?_⟩
  exact congrFun (congrArg Prod.snd s.arc.choose_spec) z

def Next (a d : Jump P A) := a.bit = false ∧ d.bit = true ∧
  a.l < d.i ∧ ask a.i = ask d.i ∧ block d.b = tag a.i a.l a.b

end Jump

end Katznelson.Gears
end
