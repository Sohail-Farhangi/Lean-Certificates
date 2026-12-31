module

public import PMix.ChartArea
public import PMix.ChartTarget

/-! # Area of the collars of a tile and a marked horizontal level -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

namespace Border

def vertical (c L : ℝ) : Set Plane := Icc (c-L) (c+L) ×ˢ Icc 0 1

def horizontal (a W y L : ℝ) : Set Plane := Icc a (a+W) ×ˢ Icc (y-L) (y+L)

def rim (a w r W y L : ℝ) : Set Plane :=
  (vertical a L ∪ vertical (a+w) L) ∪ (horizontal a W r (3*L) ∪ horizontal a W y L)

theorem compact_rim (a w r W y L : ℝ) : IsCompact (rim a w r W y L) :=
  ((isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc)).union
    ((isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc))

theorem v_area {L : ℝ} (hl : 0 < L) (a : ℝ) : volume.real (vertical a L) = 2*L := by
  rw [vertical,Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Icc,
    Real.volume_real_Icc,max_eq_left (by linarith),max_eq_left (by norm_num)]
  ring

theorem h_area {L W : ℝ} (hl : 0 < L) (hw : 0 < W) (a y : ℝ) :
    volume.real (horizontal a W y L) = W*(2*L) := by
  rw [horizontal,Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Icc,
    Real.volume_real_Icc,max_eq_left (by linarith),max_eq_left (by linarith)]
  ring

theorem rim_bound {L W : ℝ} (hl : 0 < L) (hw : 0 < W) (a w r y : ℝ) :
    volume.real (rim a w r W y L) ≤ (4+8*W)*L := by
  refine (measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _)
    (measureReal_union_le _ _)).trans ?_)
  rw [v_area hl,v_area hl,h_area (by positivity) hw,h_area hl hw]
  exact le_of_eq (by ring)

end Border

end PMix.Reversal
