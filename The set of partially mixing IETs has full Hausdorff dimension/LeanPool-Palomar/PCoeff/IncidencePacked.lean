module

public import PCoeff.IncidenceMove

/-! # One direction of a volume estimate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}


theorem packed (hr : 0 < r) (hd : 0 < d)
    (he : E ⊆ band f r) (hv : f v = 1)
    (hm : MeasurableSet E) (hF : volume F ≠ ∞)
    (hs : ∀ x, ∀ t ∈ Icc (0:ℝ) d, x + t • v ∈ E → x ∈ F) :
    d * volume.real E ≤ 3 * r * volume.real F := by
  let m := ⌊d / (3*r)⌋₊ + 1
  have hE : E ⊆ F := fun x hx ↦ hs x 0 ⟨le_rfl,hd.le⟩ (by simpa)
  have hi : (⋃ i : Fin m, move E v r i) ⊆ F := by
    refine iUnion_subset fun i x hx ↦ hs _ _ ⟨by positivity,?_⟩ hx
    have hl : i.val ≤ ⌊d/(3*r)⌋₊ := Nat.le_of_lt_succ i.isLt
    rw [← le_div_iff₀ (by positivity : 0 < 3*r)]
    exact (Nat.cast_le.mpr hl).trans (Nat.floor_le (by positivity))
  have h₁ := measureReal_mono hi hF
  rw [move_union hr he hv hm (measure_ne_top_of_subset hE hF)] at h₁
  have h₂ : d ≤ 3*r*m := by
    rw [mul_comm,← div_le_iff₀ (by positivity : 0 < 3*r)]
    simpa only [m,Nat.cast_succ] using (Nat.lt_floor_add_one (d/(3*r))).le
  refine (mul_le_mul_of_nonneg_right h₂ measureReal_nonneg).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

theorem ball_fin (x : Space k) (R : ℝ) : volume (closedBall x R) ≠ ∞ :=
  (isCompact_closedBall x R).measure_lt_top.ne

theorem subtract_shift (ht : t ∈ Icc (0:ℝ) d) (hv : d * ‖v‖ ≤ M)
    (hx : x + t • v ∈ closedBall 0 R) : x ∈ closedBall 0 (R+M) := by
  rw [mem_closedBall,dist_zero_right] at hx ⊢
  have he : ‖t • v‖ ≤ M := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans hv
  exact (le_of_eq (congrArg norm (add_sub_cancel_right x (t • v)).symm)).trans
    ((norm_sub_le _ _).trans (add_le_add hx he))

end Incidence

end PMix.Fixed
