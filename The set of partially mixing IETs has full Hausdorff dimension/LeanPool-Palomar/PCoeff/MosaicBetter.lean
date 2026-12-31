module

public import PCoeff.MosaicRestrictClose

/-! # Unnormalized lower bound against all strictly better scores -/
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

theorem area_pos (H : Block p A J 1) (hx : x ∈ slice J) (hy : y ∈ source p A) :
    0 < height p y ⬝ᵥ scene H x := by
  rw [scene,width_map C H hx.2,dotProduct_smul,smul_eq_mul]
  exact mul_pos (mass_pos (C.loop H).positiveColumns.col hx.2)
    ((fee_pos C).trans_le (area_normal C hs (width_apply C H hx).1 hy).1)

theorem not_better (hx : x ∈ slice J) (hy : y ∈ source p A)
    (hd : d < u) (hh : Wins H d x y f)
    (hl : u * (height p y ⬝ᵥ scene H x) ≤ loss p f (scene H x) y) : False := by
  have ht := level_eq C hs hx hh.1 d y
  have hi : 0 < den H x := mass_pos (C.loop H).positiveColumns.col hx.2
  have ha := area_pos C hs H hx hy
  have he : Return.level H d x y f ≤ 0 := by
    rw [ht]
    refine mul_nonpos_of_nonneg_of_nonpos hi.le ?_
    rw [Pencil.residual,loss]
    linarith only [hh.2.2]
  rw [Return.level,Pencil.residual] at he
  linarith only [he,hl,mul_lt_mul_of_pos_right hd ha]

end Mosaic

end PMix.Fixed
