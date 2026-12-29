module
public import Covers.Coupler

/-! An active mask modifies one socket of one sign, never both. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion
open Routing Gears Gears.UnitAt Belief.Law

variable {S : Set Profile} {t : ℕ} {r : Specs}

namespace Interval
variable {p : S} {a : Interval} (f : Plug t → Bud)

def sw (c : Plug t) (g : Plug t → Bud) : Plug t → Bud := by
  classical
  exact fun d => if d = c then (g d).act (tip t) 1 else g d

theorem send (h : a.armed t) (hd : p.val (ask a.i) ≠ a.bit) :
    patch p t (sw (plug a.v h.1) f) = a.paintGate t (patch p t f) := by
  classical
  funext b v
  by_cases hv : uses p t b v
  · simp only [patch,dite_eq_left hv,paintGate,sw]
    by_cases he : v = a.v
    · subst v
      have hb : b = a.bit := by
        have hh := hv.2
        unfold i at hd
        exact (show ∀ c b d : Bool, c ≠ b → c ≠ d → b = d by decide) _ _ _ hh hd
      simp [hb,h]
    rw [ite_eq_right (fun hh => he (plug_inj hh)),ite_eq_right (fun hh => he hh.2.2)]
  simp only [patch,dite_eq_right hv,paintGate,Bud.act_blank,ite_self]

theorem no_send (h : ¬ (a.armed t ∧ p.val (ask a.i) ≠ a.bit)) :
    a.paintGate t (patch p t f) = patch p t f := by
  classical
  funext b v
  rw [paintGate]
  split
  · rename_i hh
    have nh : ¬uses p t b v := fun g => h ⟨hh.1,by rw [← hh.2.1,i,← hh.2.2]; exact g.2⟩
    rw [patch,dite_eq_right nh,Bud.act_blank]
  rfl

end Interval

end Katznelson.Stages
end
