module

public import PCoeff.EdgeClipped
public import PCoeff.EdgeCrossing

/-! # Only the deficit below the shift can contribute -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}



theorem shear_bound (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (v : Fin k → ℝ) (s : ℝ) :
    |share (good p x v s) (off e x y) - share (good p x v s) (moved q e y)| ≤
      min (x e.winner) |s| - min (y e.winner) |s| := by
  let F := (fun t ↦ t + stepShift p e x) ⁻¹' good p x v s
  have hc := h.cuts hp hw
  have hf : MeasurableSet F := (meas_good ..).preimage (measurable_id.add_const _)
  have he : share F (off e x y) = share (good p x v s) (moved q e y) := by
    have ht : F ∩ off e x y =
        (fun t ↦ t + stepShift p e x) ⁻¹' (good p x v s ∩ moved q e y) := by
      ext t
      rw [Set.mem_inter_iff,Set.mem_preimage,Set.mem_preimage,Set.mem_inter_iff,← moved_iff hc hw h.1]
    rw [share,ht,measureReal_def,measure_preimage_add_right]
    rfl
  rw [← he]
  let L := position (p.winning e.side) x e.winner
  refine (overlap_diff (meas_good ..) hf (a:=∑ i, y i) (b:=(∑ i, y i)+x e.loser)
    (c:=L+|s|) (fun _ ht hs ↦ switched_after hp hc hw ht hs)
    (le_add_of_nonneg_right (hw.1 _).le)).trans_eq ?_
  rw [← hc.win_tail,add_assoc,show y e.winner + x e.loser = x e.winner by
    linarith only [hw.2.2.1],← add_min,← add_min,add_sub_add_left_eq_sub]

end Edge
end PMix.Fixed
