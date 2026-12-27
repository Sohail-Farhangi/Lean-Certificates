module
public import Revision.XKFactors
public import Revision.XBCriterion

/-! The successive layer inherits a genuine compact group topology. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter

variable {K : Type} [Group K] [TopologicalSpace K] [T2Space K] [CompactSpace K] [Right K]
theorem center_topology (H : Subgroup K) (hh : IsClosed (H : Set K))
    (hz : ∀ a ∈ H, ∀ g : K, Commute a g) : IsTopologicalGroup H := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hh.isCompact
  have cm : Continuous fun p : H × H => p.1 * p.2 :=
    ((joint H hh hz).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  refine {continuous_mul := cm, continuous_inv := ?_}
  apply continuous_of_isClosed_graph
  change IsClosed {p : H × H | p.1⁻¹ = p.2}
  simp only [inv_eq_iff_mul_eq_one]
  exact isClosed_eq cm continuous_const


end Katznelson.Layers
end
