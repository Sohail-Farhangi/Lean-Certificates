module
public import Revision.Cyclic
public import Revision.SemiHit

/-! No metrizability restriction on the target quotient. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SeparatelyContinuousMul G] [ContinuousInv G]
open Paper

theorem hits (a : G) {R : Set ℕ} (hb : Bohr R)
    {U : Set G} (ho : IsOpen U) (hu : 1 ∈ U) :
    ∃ n ∈ R, 0 < n ∧ a^n ∈ U := by
  let := subSemi (circle a)
  have : CompactSpace (circle a) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  obtain ⟨n,hn,hp,hf⟩ := dense_hits (dense_point a) hb
    (ho.preimage continuous_subtype_val) (show (1 : circle a).val ∈ U from hu)
  rw [Set.mem_preimage,Subgroup.coe_pow] at hf
  exact ⟨n,hn,hp,hf⟩

end Katznelson.Hull
end
