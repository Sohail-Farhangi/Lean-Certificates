module
public import Covers.Wire

/-! Simultaneous rotation of the high signal and approximate invariance on every wire. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Palette Probes Spin FiniteRotation Switches Iris
open scoped Real Quaternion

open Routing
namespace UnitAt
variable {r : Specs} {t : ℕ} (A : UnitAt r t)

theorem hi_arc {x y : A.C.X} (h : A.C.G x y) (z : A.C.MasksAt) (w : ℝ) (m : Order)
    (hm : r.M t = m.val) :
    dist (A.hi (y,z) w) (R m 1 (A.hi (x,z) w)) ≤ 5*r.δ t := by
  rw [hi,hi,R_smul,taper_turn,← hm]
  apply (shrink (Switches.clip_mem _)).trans
  exact taper_error (Switches.clip_mem _) (r.pos t)
    ((glow_diff A.C.pos.le (fun i => (A.C.side h z i).score)).trans
      (mul_le_mul_of_nonneg_left (A.C.le.trans A.C.prec.le) (by norm_num)))
    (fun hg hf => (A.C.spins h (glow_peak hf) (glow_peak hg)).le)

def Across (u v : A.H) := A.C.G u.1 v.1 ∧ u.2 = v.2

def Arc (x y : Torus) := ∀ b, A.Across (A.point x b) (A.point y b) ∧ A.wt y b = A.wt x b

theorem arc_hill {x y : Torus} (h : A.Arc x y) (m : Order) (hm : r.M t = m.val) (b : Bool) :
    dist (A.hill y b) (R m 1 (A.hill x b)) ≤ 5*r.δ t := by
  obtain ⟨⟨hg,hs⟩,he⟩ := h b
  rw [hill,hill,he,show A.point y b = ((A.point y b).1,(A.point y b).2) from rfl,← hs]
  exact A.hi_arc hg _ _ _ hm

theorem arc_wire {x y : Torus} (h : A.Arc x y) (c : Plug t) (b : Bool) :
    dist (A.wire y c b) (A.wire x c b) ≤ 5*r.δ t := by
  obtain ⟨⟨hg,hs⟩,he⟩ := h b
  rw [wire,wire,he,show A.point y b = ((A.point y b).1,(A.point y b).2) from rfl,← hs]
  exact bright_dist (r.pos t) (Or.inl (A.C.horizontal hg _ _ _)) _

end UnitAt

end Katznelson.Gears
end
