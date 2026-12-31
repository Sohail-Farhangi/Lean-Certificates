module

public import PCoeff.ScoreDiagonal
public import PCoeff.ScoreAligned

/-! # The score is transverse to the central width section -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}

open Incidence
namespace Bridge
variable (Z : Shaft S) (W : Wings S K L T n) {ε : ℝ}
  {X Y : Set (Space (p+2))} {μ ν : Measure (Space (p+2))}


theorem score_scene (m : ℕ) (u : ℝ) (x y : Space (p+2)) :
    Z.score (m*u) u x y = Z.fee x y - u * (height S.row y ⬝ᵥ scene (Z.gap m) x) := by
  rw [Z.area_eq,Z.score_apply]
  ring

theorem positive_scene (m : ℕ) (u : ℝ) (hx : x ∈ slice S.R) :
    0 < Z.score (m*u) u x (scene (Z.gap m) x) := by
  rw [Z.score_scene,diagonal S.label.axis.1,mul_zero,sub_zero,Z.fee_apply,
    Z.actual,suspended,cancel' Z.pad.walk]
  exact penalty_pos S.unflat (Z.head_pos S.cut hx) (Z.sized_pos S.cut hx m)

theorem ray_scene (m : ℕ) (u : ℝ) (hx : x ∈ rays (slice S.R)) :
    0 < Z.score (m*u) u x (scene (Z.gap m) x) := by
  obtain ⟨s,hs,v,hv,rfl⟩ := mem_rays.mp hx
  have he : scene (Z.gap m) (s • v) = s • scene (Z.gap m) v := mulVec_smul _ _ _
  rw [he,bi_scale]
  have hs' := zero_lt_one.trans_le hs.1
  exact mul_pos hs' (mul_pos hs' (Z.positive_scene _ _ hv))

end Bridge

end Mosaic

end PMix.Fixed
