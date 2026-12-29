module
public import Covers.Tape
public import Covers.Lift

/-! Only genuine mismatches between the stages of a record activate a plug. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Gears.UnitAt Routing Loom Stages Spin

variable {r : Specs} {S : Set Profile} {P : Plan S} {A : Factory r}

theorem diff_face (s : Jump P A) (x : Torus) :
    (A s.l).Arc x (diff s s.l + x) := by
  simp only [diff,spot,Jump.l,ite_true]
  exact (A _).north_arc s.edge _

theorem diff_quiet (s : Jump P A) {t : ℕ} (h : t ≠ s.l) (hv : ¬takes P s.n s.i t) :
    diff s t = 0 := by
  simp only [diff,spot,ite_eq_right h,dite_eq_right hv,sub_self]

theorem diff_mask (s : Jump P A) {t : ℕ} (h : t ≠ s.l) (hv : takes P s.n s.i t)
    (x : Torus) : (A t).Rise (plug (interval s).v hv.2.1) x (diff s t + x) := by
  simp only [diff,spot,ite_eq_right h,dite_eq_left hv]
  exact (A t).east_rise (c:=plug (interval s).v hv.2.1)
    (s.shift ⟨⟨t,hv.1⟩,hv.2⟩) x

theorem diff_local (s : Jump P A) (t : ℕ) {ε : ℝ} (he : 0 < ε)
    (h : Rate r (choices P t) t ε) (x l : Torus) (z : Belief.Law.Coin) :
    (interval s).Near (choices P t) t (raw (choices P t) (A t) x l z)
      (raw (choices P t) (A t) (diff s t + x) ((interval s).advance t l) z) ε := by
  by_cases ht : t = s.l
  · subst t
    have ha : (interval s).advance s.l l = l := by
      have heq : (interval s).script.lo s.l = 0 := ite_eq_right s.before.ne'
      rw [Interval.advance,heq,zero_smul,zero_add]
    rw [ha]
    exact Interval.near_arc h (diff_face _ _) rfl _ _
  by_cases hv : takes P s.n s.i t
  · obtain ⟨hh,hb⟩ := (takes_iff s t).mp hv
    exact Interval.near_rise h hh hb (diff_mask s ht hv _) _ _
  rw [diff_quiet _ ht hv,zero_add]
  exact Interval.near_free (mt (takes_iff s t).mpr hv) ht he _ _ _

end Katznelson.Eleven
end
