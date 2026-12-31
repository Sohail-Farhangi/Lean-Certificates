module

public import PCoeff.MosaicMissed
public import PCoeff.MosaicExactLoss
public import PCoeff.LevelMotion
public import PCoeff.SplitPrice

/-! # Unnormalized area and deficit bounds from the return test -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)


include C hs

theorem raw_loss (hx : x ∈ slice J) (hy : y ∈ source p A)
    (hu : 0 ≤ u) (hh : Wins H u x y f) :
    loss p f (scene H x) y ≤ u * Speed.length (spell H) := by
  have hd : 0 < den H x := mass_pos (C.loop H).positiveColumns.col hx.2
  have hx' := (width_apply C H hx).1
  have he : loss p f (widthMap H x) y ≤ u := by
    unfold loss
    linarith only [hh.2.2,mul_le_mul_of_nonneg_left (area_normal C hs hx' hy).2 hu]
  rw [scene,width_map C H hx.2,loss_scale hs (slice_normal C hx').1 hd (short_words C hs hh.1),
    mul_comm u]
  exact (mul_le_mul_of_nonneg_left he hd.le).trans (mul_le_mul_of_nonneg_right (den_le C H hx) hu)

include hb hw in
theorem raw_drift (hx : x ∈ slice J) (hy : y ∈ source p A)
    (hu : 0 ≤ u) (hh : Wins H u x y f) :
    |p.jump (scene H x) ⬝ᵥ f| ≤ Speed.length A * (u * Speed.length (spell H)) := by
  have hd : 0 < den H x := mass_pos (C.loop H).positiveColumns.col hx.2
  rw [scene_jump C H hx]
  refine (mul_le_mul_of_nonneg_left
    (Return.drift C hs hb hw hu (width_apply C H hx).1 hy hh.2) hd.le).trans ?_
  rw [mul_comm (den H x),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (den_le C H hx) hu)
    (inv_pos.mp (fee_pos C)).le

end Mosaic

end PMix.Fixed
