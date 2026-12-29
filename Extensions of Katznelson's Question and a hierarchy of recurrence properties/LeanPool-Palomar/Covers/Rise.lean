module
public import Covers.Wire

/-! Vertical motion rotates just the indicated wire. Shut gates ignore arbitrary phases. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Palette Probes Spin FiniteRotation Switches Iris
open scoped Real Quaternion

open Routing
namespace UnitAt
variable {r : Specs} {t : ℕ} (A : UnitAt r t)

def Rise (c : Plug t) (x y : Torus) :=
  ∀ b, A.wt y b = A.wt x b ∧ (A.point y b).1 = (A.point x b).1 ∧
    Switches.Lift c.1 c.2 (r.W t) A.C.η (A.face (A.point x b)) (A.face (A.point y b))

variable {A} {x y : Torus} {c d : Plug t}

theorem Rise.rest (h : A.Rise c x y) (e : d ≠ c) (b : Bool) :
    dist (A.wire y d b) (A.wire x d b) ≤ 5*r.δ t := by
  obtain ⟨hw,_,hv⟩ := h b
  rw [wire,wire,gate,gate,hw]
  apply bright_dist (r.pos t)
  obtain ⟨i,j⟩ := c
  obtain ⟨u,v⟩ := d
  dsimp only at *
  by_cases he : u = i
  · subst u
    exact hv.action.lateral (A.C.pos.le.trans A.C.le) A.C.precision _ (fun he => e (congrArg (Sigma.mk i) he))
  rw [hv.still _ he]
  exact Or.inl (by rw [dist_self]; exact r.pos t)

theorem Rise.selected (h : A.Rise c x y) (m : Order) (hm : r.W t = m.val) (b : Bool) :
    dist (A.wire y c b) (R m 1 (A.wire x c b)) ≤ 5*r.δ t := by
  obtain ⟨hw,_,hv⟩ := h b
  rw [wire,wire,gate,gate,hw,bright_turn,← hm]
  apply bright_dist (r.pos t)
  left
  rw [Prod.dist_eq,Switches.port,Switches.port]
  dsimp only
  rw [hv.action.start le_rfl,dist_self]
  exact max_lt (r.pos t) (hv.action.phase.trans_lt A.C.prec)

end UnitAt

end Katznelson.Gears
end
