module

public import PCoeff.MosaicUnit
public import PCoeff.AbsoluteReturn

/-! # Positive markers cannot occur through the buffer -/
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


include C

theorem marker_entry (o w : Fin k) : 1 < product ℝ (A++J) o w := by
  rw [product_append,Matrix.mul_apply]
  have hh (i) : (1:ℝ) ≤ product ℝ A o i * product ℝ J i w :=
    one_le_mul_of_one_le_of_one_le (one_le_product (C.lp _ _)) (one_le_product (C.rp _ _))
  apply C.large.trans_le
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hh i)

theorem unit_gap (hc : Clean (A++J)) (hl : Walk p l p)
    (he : (product ℝ l *ᵥ atom w) o = 1) : FirstGap p A J l := by
  by_contra hn
  obtain ⟨u,t,_,_,rfl,_,_⟩ :=
    split_bad_gap C.left C.right (Absolute.Frame.mark_len C) hc hl hn
  have hu := (marker_entry C o w).trans_le
    ((entry_right u (A++J) o w).trans (entry_left _ t o w))
  have hh : (product ℝ (u++(A++J)++t) *ᵥ atom w) o =
      product ℝ (u++(A++J)++t) o w := dot_atom _ _
  exact hu.ne (he.symm.trans hh)

end Mosaic

end PMix.Fixed
