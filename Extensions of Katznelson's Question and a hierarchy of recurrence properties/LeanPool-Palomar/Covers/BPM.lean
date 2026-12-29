module
public import Covers.Tempo

/-! The geometric estimates hold at actual integer times, not merely for abstract rotations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

abbrev T := B.E.T
abbrev R := B.labels.R
abbrev reading (x : D.X) (n : ℤ) := D.eye ((B.T ^ n).home x)

theorem first (s : Jump D.P D.A) (hs : s.bit = false) (x : D.X) :
    First B.C (D.eye x) (B.reading x (B.labels.num s)) := by
  have ht := B.C.tol
  have hh := (B.ok.jump (by positivity) s).close x
  rw [sign,ite_eq_right (by simp [hs]),Prod.dist_eq,max_lt_iff] at hh
  rcases B.H.solo s hs x with h|h
  · exact Or.inl ((dist_triangle _ _ _).trans
      ((add_le_add hh.1.le h.le).trans (by linarith)))
  exact Or.inr ((dist_triangle _ _ _).trans
    ((add_le_add hh.2.le h.le).trans (by linarith)))

theorem second (i : ℕ) (x : D.X) (h : (prob (D.row x i)).mass (Answer.test (i,false)) = 0) :
    Second B.C (D.eye x) (B.reading x (B.labels.L i)) := by
  have hh := (B.ok.lag i).close x
  have ht := B.C.tol
  have hl := (tol_le (show 0 < B.C.ε/32 by positivity) i).trans
    (by linarith : B.C.ε/32 ≤ B.C.ε/4)
  rw [Prod.dist_eq,max_lt_iff] at hh
  obtain ⟨hg,hd⟩ := D.exact_lag i x h
  unfold Second
  rw [← hg,← hd]
  exact ⟨hh.1.le.trans hl,hh.2.le.trans hl⟩

theorem separate {a d : Jump D.P D.A} (h : a.Next d) (x : D.X) :
    Split B.C (D.eye x) (B.reading x (B.labels.num a - B.labels.num d)) := by
  have ht := B.C.tol
  have hh := (B.ok.comparison (by positivity) h).close x
  rw [Prod.dist_eq,max_lt_iff] at hh
  rcases B.H.dual h x with h'|h'
  · exact Or.inl ((dist_triangle _ _ _).trans_lt
      ((add_le_add hh.1.le h'.le).trans_lt (by linarith)))
  exact Or.inr ((dist_triangle _ _ _).trans_lt
    ((add_le_add hh.2.le h'.le).trans_lt (by linarith)))

theorem positive : 0 ∉ B.R := by
  rintro ⟨a,d,h,he⟩
  have h0 := Int.natAbs_eq_zero.mp he.symm
  have hh := B.separate h (Classical.arbitrary _)
  rw [reading,h0,zpow_zero,id_home] at hh
  exact apart B.C hh

end Katznelson.Eleven.Tempo
end
