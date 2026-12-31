module

public import PCoeff.FabricField
public import PCoeff.FabricMeas

/-! # The two base permutations have displacements in the coordinate field -/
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


theorem extent_mem (i : Fin k) : B.extent i ∈ B.field := by
  rw [B.whole]
  exact B.field.sub_mem (B.khigh _) (B.klow _)

theorem across_jump (p : Strip B.r) :
    (B.acrossMap.base p).val.2 - p.val.2 ∈ B.field := by
  obtain ⟨q,rfl⟩ := B.stack.surjective p
  change (B.glue (B.stack q)).val.2 - (B.stack q).val.2 ∈ B.field
  rw [B.glue_eq]
  have h₁ : (B.stack q).val.2 - q.val.2 ∈ B.field := by
    change (unstackRaw B.a B.b B.r q.val).2 - q.val.2 ∈ B.field
    unfold unstackRaw
    split
    · simpa using B.field.neg_mem (B.kr B.a)
    simp
  have h₂ : (B.pattern.weave q).val.2 - q.val.2 ∈ B.field := by
    change (weaveRaw B.left B.other B.high B.r B.extent q.val).2 - q.val.2 ∈ B.field
    unfold weaveRaw
    split
    · simp
    dsimp
    convert B.field.sub_mem (B.kr (B.other q.val.1)) (B.extent_mem q.val.1) using 1
    ring
  simpa only [sub_sub_sub_cancel_right] using B.field.sub_mem h₂ h₁

theorem up_jump (p : Strip B.w) :
    (B.upMap.base p).val.2 - p.val.2 ∈ B.field := by
  have h := congrArg Subtype.val (B.enter p)
  rw [B.top_eq,B.bottom_eq] at h
  rw [show (B.upMap.base p).val.2 - p.val.2 =
      B.R p.val.1 - B.L (B.upMap.base p).val.1 by linarith]
  exact B.field.sub_mem (B.kR _) (B.kL _)


end Sheet

end Fabric

end PMix.Fixed
