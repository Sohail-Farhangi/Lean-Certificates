module

public import PMix.SeamBorel

/-! # Return exchange on the vertical strips -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)

theorem mtop : Measurable C.top :=
  (((measurable_of_countable B.L).comp measurable_subtype_coe.fst).add
    measurable_subtype_coe.snd).subtype_mk

theorem mbottom : Measurable C.bottom :=
  (((measurable_of_countable B.R).comp measurable_subtype_coe.fst).add
    measurable_subtype_coe.snd).subtype_mk

theorem up_regular : C.upMap.Regular := by
  have := strip_std B.w
  exact ⟨(inverse_meas _ C.mtop).comp C.mbottom,
    (inverse_meas _ C.mbottom).comp C.mtop,
    (measurable_of_countable B.r).comp measurable_subtype_coe.fst⟩

theorem up_jump (p : Strip B.w) :
    (C.upMap.base p).val.2 - p.val.2 ∈ K := by
  have h := congrArg Subtype.val (C.enter p)
  rw [C.top_eq,C.bottom_eq] at h
  rw [show (C.upMap.base p).val.2 - p.val.2 =
      B.R p.val.1 - B.L (C.upMap.base p).val.1 by linarith]
  exact K.sub_mem (B.kR _) (B.kL _)

end Rows
end Board
end PMix.Sectors
