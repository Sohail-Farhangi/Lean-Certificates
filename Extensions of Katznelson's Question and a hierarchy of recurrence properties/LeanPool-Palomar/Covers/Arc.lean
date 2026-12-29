module
public import Covers.Rate
public import Covers.Send

/-! Local comparison at a high endpoint, with no active mask there. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion
open Routing Gears Gears.UnitAt Belief.Law

variable {S : Set Profile} {t : ℕ} {r : Specs}

namespace Interval
variable {a : Interval} {p : S} {A : UnitAt r t} {x y l : Torus} {s : Coin} {ε : ℝ}

theorem cap_turn {u : Iris.Order} (v : Duo) (h : Capped v) (a : ℤ) :
    Capped (fun b => R u a (v b)) := by
  intro b
  change ‖(twist u.val a).val * v b‖ ≤ 1
  rw [norm_mul,Spin.norm,one_mul]
  exact h _

theorem near_arc (R₀ : Rate r p t ε) (h : A.Arc x y) (hl : t = a.l) (l : Torus) (s : Coin) :
    a.Near p t (raw p A x l s) (raw p A y l s) ε := by
  let w := (summit A x).act (peakAt t) 1
  have hn : ¬a.armed t := fun hh => hl.not_lt hh.2
  refine ⟨assemble p t ((l,w,s),band A x),⟨(no_send _ (fun hh => hn hh.1)).symm,
    fun hh => (hn hh).elim,fun _ => ?_⟩, R₀.ok _ _ _ _ _ _ ?_ ?_⟩
  · have ne : t ≠ a.i := fun e => a.lt.ne' (hl.symm.trans e)
    simp [assemble,raw,Interval.script,Answer.Path.route,change,w,peakAt,hl,a.lt.ne']
  · unfold w summit
    rw [← fuse_turn]
    exact R₀.hill _ _ (A.hill_bound _) (cap_turn _ (A.hill_bound _) _)
      (A.arc_hill h _ R₀.hm)
  exact fun c => R₀.wire _ _ (A.wire_bound _ _) (A.wire_bound _ _) (A.arc_wire h c)

end Interval

end Katznelson.Stages
end
