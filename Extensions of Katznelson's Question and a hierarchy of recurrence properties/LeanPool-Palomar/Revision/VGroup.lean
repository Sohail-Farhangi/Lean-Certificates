module
public import Revision.UResults

/-! The compact subgroup of the enveloping group fixing an isometric factor pointwise. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function



open Drive

variable {X Y : Type} [MetricSpace X] [CompactSpace X] [TopologicalSpace Y]
    (T : System X) [hd : Fact (Distal T)] (π : X → Y)

def vertical : Subgroup (E T) where
  carrier := {p | ∀ x, π (p.val x) = π x}
  one_mem' _ := rfl
  mul_mem' {p q} hp hq x := (hp (q.val x)).trans (hq x)
  inv_mem' {p} hp x := by
    have he : p.val ((p⁻¹).val x) = x := congrFun (congrArg E.val (mul_inv_cancel p)) x
    exact (hp ((p⁻¹).val x)).symm.trans (congrArg π he)

theorem vertical_compact [T2Space Y] (hπ : Continuous π) : CompactSpace (vertical T π) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {p : E T | ∀ x, π (p.val x) = π x}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq
    (hπ.comp ((continuous_apply x).comp (em T).continuous)) continuous_const

def vx (p : vertical T π) (x : X) := p.val.val x
omit [TopologicalSpace Y] in
theorem vx_cont (x : X) : Continuous fun p : vertical T π => vx T π p x :=
  (continuous_apply x).comp ((em T).continuous.comp continuous_subtype_val)

end Katznelson.Hull
end
