module

public import PMix.PhaseTransfer

/-! # Transfer identity written on the original probability space -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

open MeasureTheory
namespace Return
variable (C : B.Rows) (D : T.Rows)


open PMix.Twist Period Filter
open scoped Classical Topology
variable {z w : Book (n+1)}


variable (F : Return B T c)
include F

def rewind (w : Book (n+1)) (t : ℝ) := D.voice w (c*t) ∘ (F.invert C D).symm

def initialPhase (z : Book (n+1)) :=
  prephase C D c z ∘ (F.invert C D).symm

theorem rewind_phase (hw : Tuned w) (t : ℝ) : IsPhase (F.rewind C D w t) :=
  ((D.voiced hw).unit (c*t)).comp (F.invert C D).symm.measurable

theorem initial_phase (hz : Tuned z) : IsPhase (F.initialPhase C D z) :=
  (F.prephase_valid C D hz).comp (F.invert C D).symm.measurable

theorem transfer_old (h : Steers B.r T.r c z w) (hz : Tuned z) (t : ℝ) (p : C.Points) :
    C.voice z t p * F.initialPhase C D z p =
      F.initialPhase C D z (C.V.move t p) * F.rewind C D w t p := by
  let E := F.invert C D
  have hu : unwrap C D c (E.symm p) = p := E.apply_symm_apply p
  have ht : E.symm (C.V.move t p) = D.V.move (c*t) (E.symm p) := by
    apply E.injective
    rw [E.apply_symm_apply]
    change _ = unwrap C D c _
    rw [F.vertical C D,hu,inv_mul_cancel_left₀ F.pos.ne']
  have ha := F.phase_transfer C D h hz (E.symm p) (c*t)
  rw [hu,inv_mul_cancel_left₀ F.pos.ne',← ht] at ha
  exact ha

end Return
end PMix.Zip
