module

public import PCoeff.AbsoluteIndependent
public import PCoeff.LineageCalibrated

/-! # The reduced row of a two-sided history -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

open PMix.Fixed PMix.Fixed.Beds PMix.Fixed.Radial
variable {π : Equiv.Perm (Fin (n+2))} (C : Channeled π) (O : Origin C.row)
  {a p u : ℝ} {ι : Type} [Fintype ι]

open PMix.Fixed.Tape
namespace Rear
variable (B : Fixed.Absolute.Frame C.row) (Y : ℤ → Parcel C)


def row (i : ℤ) :=
  Suspend.height C.row (C.spot (unroll Y) (seam Y i)).z ᵥ* B.inc

theorem pos (i : ℤ) (j : Fin B.dim) : 0 < row C B Y i j := by
  rw [row,B.inc_row]
  exact (C.cut.pos_inv C.L).1.trans_le
    (source_floor C.cut C.standard (C.spot (unroll Y) (seam Y i)).rear _)

theorem basic (i : ℤ) :
    row C B Y i ᵥ* B.cut = Suspend.height C.row (C.spot (unroll Y) (seam Y i)).z :=
  B.factor (Fixed.Absolute.Frame.height_basic C.standard.1 _)

theorem free (i : ℤ) (h : Window.Independent (row C B Y i)) :
    (C.spot (unroll Y) 0).free := by
  apply (C.spot_free (unroll Y) (seam Y i) 0).mp
  exact B.independent C.standard.1 (Fixed.Absolute.Frame.height_basic C.standard.1 _) h

def act (w : Parcel C) := B.down (product ℝ (spell w.word))

end Rear

end PMix.Lineage
