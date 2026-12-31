module

public import PMix.SeamUpRegular
public import PMix.SeamAcrossRegular
public import PMix.SuspensionRealTime

/-! # Measurability at all real times -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem mswap : Measurable C.swap :=
  ((measurable_subtype_coe.fst.subtype_coe.fst.prodMk
    measurable_subtype_coe.snd).subtype_mk.prodMk
    measurable_subtype_coe.fst.subtype_coe.snd).subtype_mk

theorem mback : Measurable C.swap.symm :=
  ((measurable_subtype_coe.fst.subtype_coe.fst.prodMk
    measurable_subtype_coe.snd).subtype_mk.prodMk
    measurable_subtype_coe.fst.subtype_coe.snd).subtype_mk

theorem horizontal_meas (s : ℝ) : Measurable (C.H.move s) :=
  RoofMap.realize_meas C.swap B.across_regular C.mswap C.mback s

theorem vertical_meas (s : ℝ) : Measurable (C.V.move s) :=
  RoofMap.realize_meas (Equiv.refl C.Points) C.up_regular measurable_id measurable_id s

end Rows
end Board
end PMix.Sectors
