module
public import Covers.Active
public import Covers.Silence

/-! An accurately manufactured device acts as required on a single zero. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Device
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin

variable {S : Set Profile} (D : Device S)

structure Sound (ε : ℝ) where
  acc : Accuracy D.ps ε
  table : ∀ t, Rate D.r (D.ps t) t (acc.δ t)

variable {D} {ε : ℝ}

theorem Sound.local_step (H : D.Sound ε) (s : Jump D.P D.A) (t : ℕ) (d : Dial) :
    (interval s).Near (D.ps t) t (D.read t d) (D.read t (stroke s t + d)) (H.acc.δ t) := by
  unfold read front stroke
  simp only [Pi.add_apply,tape_addr,tape_small,
    tape_quiet s t 3 (le_refl _),zero_add]
  exact diff_local s t (H.acc.pos t) (H.table t) _ _ _

open Charts (quarter)

theorem Sound.solo (H : D.Sound ε) (s : Jump D.P D.A) (hs : s.bit = false) (x : D.X) :
    let y := (D.L.ray (s.l+1) (stroke s)).home x
    dist (D.eye y).1 (quarter * (D.eye x).1) < ε ∨ dist (D.eye y).2 (D.eye x).2 < ε := by
  obtain ⟨ht,hc⟩ := D.same x (stroke_bound s) (tape_quiet s)
  have h := Interval.robust_zero H.acc (chosen s) hs ht hc (fun t => H.local_step s t _)
  rw [D.seen] at h
  exact h

theorem Sound.dual (H : D.Sound ε) {a d : Jump D.P D.A} (h : a.Next d) (x : D.X) :
    let y := (D.L.ray (a.l+1) (stroke a) * D.L.ray (d.l+1) (stroke d)).home x
    dist (D.eye y).1 (quarter * (D.eye x).1) < ε ∨
      dist (D.eye y).2 (quarter * (D.eye x).2) < ε := by
  obtain ⟨ht,hc⟩ := D.same x (sum_bound h) (quiet_pair a d)
  have eq : D.L.ray (a.l+1) (stroke a) * D.L.ray (d.l+1) (stroke d) =
      D.L.ray (d.l+1) (stroke a + stroke d) := by
    rw [D.L.ray_eq (stroke_bound a),D.L.ray_eq (stroke_bound d),D.L.ray_eq (sum_bound h)]
    exact (D.L.turn_add _ _ _).symm
  dsimp only
  rw [eq,← D.seen x (sum_bound h) (quiet_pair a d)]
  apply Interval.robust_pair H.acc (chosen a) (chosen d) (pair h) ht hc
  intro t
  simp only [changed,still,Pi.add_apply,show (interval a).l = a.l from rfl]
  by_cases he : t ≤ a.l
  · rw [ite_eq_left he,off_range d (Or.inl (he.trans_lt h.2.2.1)),add_zero]
    exact H.local_step a t _
  rw [ite_eq_right he,off_range a (Or.inr (not_le.mp he)),zero_add]
  exact H.local_step d t _

end Katznelson.Eleven.Device
end
