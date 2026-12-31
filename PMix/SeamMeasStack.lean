module

public import PMix.SeamBorel

/-! # Measurability of the horizontal seams -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
variable (B : Board e n)

theorem msplit (b : Bool) : Measurable (B.splitRaw b) := by
  unfold splitRaw
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (Measurable.ite (measurableSet_lt measurable_snd measurable_const) ?_ ?_) ?_
  · exact measurable_const.prodMk measurable_snd
  · exact measurable_const.prodMk (measurable_snd.sub measurable_const)
  exact ((measurable_of_countable Fin.castSucc).comp measurable_fst).prodMk measurable_snd

theorem mstack (b : Bool) : Measurable (B.stack b) :=
  ((B.msplit b).comp measurable_subtype_coe).subtype_mk

theorem stack_jump (b : Bool) (p : Strip B.extent) :
    (B.stack b p).val.2 - p.val.2 ∈ K := by
  change (B.splitRaw b p.val).2 - p.val.2 ∈ K
  unfold splitRaw
  split
  · split
    · simp
    simpa using K.neg_mem (B.kr (endLabel n b))
  simp

end Board
end PMix.Sectors
