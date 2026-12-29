module
public import Covers.Arc

/-! At a mask move the comparison is exact on the high signal when the guard is not full. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion
open Routing Gears Gears.UnitAt Belief.Law

variable {S : Set Profile} {t : ℕ} {r : Specs}

namespace Interval
variable {a : Interval} {p : S} {A : UnitAt r t} {x y l : Torus} {s : Coin} {ε : ℝ}

def advance (a : Interval) (t : ℕ) (l : Torus) := a.script.lo t • root (common t).val + l

theorem bud_zero (b : Bud) (u : Iris.Order) : b.act u 0 = b :=
  Subtype.ext (Prod.ext (zero_R _ _) rfl)

theorem near_rise (R₀ : Rate r p t ε) (ha : a.armed t) (hd : p.val (ask a.i) ≠ a.bit)
    (h : A.Rise (plug a.v ha.1) x y) (l : Torus) (s : Coin) :
    a.Near p t (raw p A x l s) (raw p A y (a.advance t l) s) ε := by
  classical
  let c := plug a.v ha.1
  have hel : (raw p A x l s).2 a.bit a.v = band A x c := by
    change patch p t (band A x) _ _ = _
    exact dite_eq_left (show uses p t a.bit a.v from ⟨ha.1,hd⟩)
  refine ⟨assemble p t ((a.advance t l,summit A y,s),sw c (band A x)),
    ⟨send _ ha hd,?_,?_⟩, R₀.ok _ _ _ _ _ _ (by rw [dist_self]; exact R₀.pos) ?_⟩
  · intro _ _ hh
    rw [hel] at hh
    exact h.solid hh _
  · intro hh
    have th := hh ha
    rw [hel] at th
    have eq : a.script.hi t = 0 := ite_eq_right ha.2.ne
    rw [change,eq,bud_zero]
    change (a.advance t l,summit A y,s) = (a.advance t l,summit A x,s)
    rw [summit,summit,h.hold th]
  intro d
  by_cases e : d = c
  · subst d
    rw [sw,ite_eq_left rfl,band,band,← fuse_turn]
    exact R₀.wire _ _ (A.wire_bound _ _) (cap_turn _ (A.wire_bound _ _) _)
      (h.selected _ R₀.hw)
  rw [sw,ite_eq_right e]
  exact R₀.wire _ _ (A.wire_bound _ _) (A.wire_bound _ _) (h.rest e)

theorem near_free (hn : ¬ (a.armed t ∧ p.val (ask a.i) ≠ a.bit))
    (ht : t ≠ a.l) (he : 0 < ε) (x l : Torus) (s : Coin) :
    a.Near p t (raw p A x l s) (raw p A x (a.advance t l) s) ε := by
  refine ⟨raw p A x (a.advance t l) s,⟨(no_send _ hn).symm,fun h e => (hn ⟨h,e⟩).elim,?_⟩,
    lt_of_eq_of_lt (dist_self _) he⟩
  intro _
  have eq : a.script.hi t = 0 := ite_eq_right ht
  rw [change,eq,bud_zero]
  rfl

end Interval

end Katznelson.Stages
end
