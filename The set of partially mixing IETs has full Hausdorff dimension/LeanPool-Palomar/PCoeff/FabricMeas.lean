module

public import PCoeff.FabricCoords
public import PMix.SuspensionRealTime

/-! # Measurability of the two motions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)

theorem mtop : Measurable B.top :=
  (((measurable_of_countable B.L).comp measurable_subtype_coe.fst).add
    measurable_subtype_coe.snd).subtype_mk

theorem mbottom : Measurable B.bottom :=
  (((measurable_of_countable B.R).comp measurable_subtype_coe.fst).add
    measurable_subtype_coe.snd).subtype_mk

theorem up_regular : B.upMap.Regular := by
  have := strip_std B.w
  exact ⟨(inverse_meas _ B.mtop).comp B.mbottom,
    (inverse_meas _ B.mbottom).comp B.mtop,
    (measurable_of_countable B.r).comp measurable_subtype_coe.fst⟩

theorem mswap : Measurable B.swap :=
  ((measurable_subtype_coe.fst.subtype_coe.fst.prodMk
    measurable_subtype_coe.snd).subtype_mk.prodMk
    measurable_subtype_coe.fst.subtype_coe.snd).subtype_mk

theorem mback : Measurable B.swap.symm :=
  ((measurable_subtype_coe.fst.subtype_coe.fst.prodMk
    measurable_subtype_coe.snd).subtype_mk.prodMk
    measurable_subtype_coe.fst.subtype_coe.snd).subtype_mk

theorem horizontal_meas (s : ℝ) : Measurable (B.H.move s) :=
  RoofMap.realize_meas B.swap B.across_regular B.mswap B.mback s

theorem vertical_meas (s : ℝ) : Measurable (B.V.move s) :=
  RoofMap.realize_meas (Equiv.refl B.Points) B.up_regular measurable_id measurable_id s


end Sheet

end Fabric

end PMix.Fixed
