module

public import PCoeff.LineAdd

/-! # Row positions, lengths and jumps as integral forms -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}


theorem line_pos (L : List (Fin k)) (i : Fin k) :
    Line L.length (fun x ↦ position L x i) := by
  induction L with
  | nil => exact zero_line k
  | cons j L ih =>
    by_cases he : i = j
    · simpa only [position,he,ite_eq_left] using
        (zero_line k).mono (Nat.zero_le (j::L).length)
    simpa only [position,ite_eq_right he,List.length_cons,add_comm] using (coord j).add ih

theorem line_span (L : List (Fin k)) :
    Line L.length (fun x ↦ spanLen L x) := by
  induction L with
  | nil => exact zero_line k
  | cons j L ih =>
    simpa only [spanLen,List.map_cons,List.sum_cons,List.length_cons,add_comm] using
      (coord j).add ih

def fee (p : Rows (Fin k)) := p.bottom.length + p.top.length + 1

theorem line_jump (p : Rows (Fin k)) (i : Fin k) :
    Line (fee p) (fun x ↦ p.jump x i) :=
  ((line_pos p.bottom i).sub (line_pos p.top i)).mono (Nat.le_succ _)

theorem line_up (p : Rows (Fin k)) (i : Fin k) :
    Line (fee p) (fun x ↦ Suspend.up p x i) :=
  (line_pos p.top i).mono (by unfold fee; omega)

theorem line_dn (p : Rows (Fin k)) (i : Fin k) :
    Line (fee p) (fun x ↦ dn p x i) :=
  (line_pos p.bottom i).neg.mono (by unfold fee; omega)

end Pencil

end PMix.Fixed
