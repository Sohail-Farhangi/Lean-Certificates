module

public import PCoeff.FabricPattern
public import PCoeff.FabricUnstack
public import PCoeff.FabricWeave
public import PMix.SuspensionDrawing
public import PMix.SuspensionMeas

/-! # The horizontal gluing map across vertical edges -/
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


def stack : Strip B.extent ≃ Strip B.r := unstack B.neq B.live

def glue : Equiv.Perm (Strip B.r) := B.stack.symm.trans B.pattern.weave

theorem glue_eq (q : Strip B.extent) : B.glue (B.stack q) = B.pattern.weave q := by
  simp [glue]

def acrossMap : RoofMap (Strip B.r) where
  base := B.glue
  roof p := B.w p.val.1
  lower := B.d
  pos := B.room.pos
  bound p := B.room.wide p.val.1

theorem across_regular : B.acrossMap.Regular := by
  have := strip_std B.extent
  have := strip_std B.r
  have hm : Measurable B.stack := unstack_meas B.neq B.live
  have hg : Measurable B.glue := B.pattern.weave_meas.comp (inverse_meas _ hm)
  exact ⟨hg,inverse_meas _ hg,(measurable_of_countable B.w).comp measurable_subtype_coe.fst⟩

end Sheet

end Fabric

end PMix.Fixed
