module

public import PMix.SeamMeasStack
public import PMix.SeamMeasSign

/-! # Measurability of the horizontal seams -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
variable (B : Board e n)

theorem across_regular : B.acrossMap.Regular := by
  have := strip_std B.extent
  have := strip_std B.r
  have := signed_std B.low B.high
  have hl : Measurable B.leftJoin := B.msigned _ _ _
  have hr : Measurable B.rightJoin := B.msigned _ _ _
  have hg : Measurable B.glue :=
    (B.mstack true).comp ((inverse_meas _ hl).comp ((inverse_meas _ B.mwest).comp
      (hr.comp (inverse_meas _ (B.mstack false)))))
  exact ⟨hg,inverse_meas _ hg,(measurable_of_countable B.w).comp measurable_subtype_coe.fst⟩

theorem across_jump (p : Strip B.r) :
    (B.acrossMap.base p).val.2 - p.val.2 ∈ K := by
  let z := (B.stack false).symm p
  let q := B.west.symm (B.rightJoin z)
  let t := B.leftJoin.symm q
  have hb : (B.stack false z).val.2 - z.val.2 ∈ K := B.stack_jump false z
  rw [show B.stack false z = p from Equiv.apply_symm_apply _ _] at hb
  have ht : (B.stack true t).val.2 - t.val.2 ∈ K := B.stack_jump true t
  have hl (i : Fin n) : B.low i ∈ K := B.ka _ (lower i).isLt.le
  have he : t.val.2 = B.low q.val.1 + (z.val.2 - B.low (z.val.1+1)) := rfl
  change (B.stack true t).val.2 - p.val.2 ∈ K
  rw [show (B.stack true t).val.2 - p.val.2 = ((B.stack true t).val.2 - t.val.2) +
    (B.low q.val.1 - B.low (z.val.1+1)) - (p.val.2 - z.val.2) by linarith]
  exact K.sub_mem (K.add_mem ht (K.sub_mem (hl _) (hl _))) hb

end Board
end PMix.Sectors
