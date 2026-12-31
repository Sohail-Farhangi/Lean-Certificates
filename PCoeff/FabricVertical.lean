module

public import PCoeff.FabricBase
public import PMix.SuspensionEquiv

/-! # The first-return roof map over both interval parametrizations -/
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

def upMap : RoofMap (Strip B.w) where
  base := B.bottom.trans B.top.symm
  roof p := B.r p.val.1
  lower := B.d
  pos := B.room.pos
  bound p := B.large p.val.1

theorem top_eq (p : Strip B.w) : (B.top p).val = B.L p.val.1 + p.val.2 := rfl
theorem bottom_eq (p : Strip B.w) : (B.bottom p).val = B.R p.val.1 + p.val.2 := rfl

theorem enter (p : Strip B.w) :
    B.top (B.upMap.base p) = B.bottom p := by
  exact B.top.apply_symm_apply (B.bottom p)

theorem separate {i j : Fin k} {x y : ℝ} (hx : x ∈ Ico 0 (B.w i))
    (hy : y ∈ Ico 0 (B.w j)) (hh : B.L i + x = B.L j + y) : i = j := by
  have he := B.top.injective (a₁ := ⟨(i,x),hx⟩) (a₂ := ⟨(j,y),hy⟩) (Subtype.ext hh)
  exact congrArg (fun p : Strip B.w ↦ p.val.1) he


end Sheet

end Fabric

end PMix.Fixed
