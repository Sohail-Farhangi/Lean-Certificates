module
public import Revision.RMinimum
public import Revision.RTests

/-! Minimality for arbitrary nonempty families of closed matrix subgroups containing the ambient group. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open Curves NormedSpace
variable {K E : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  (ρ : Model K E)

include ρ in
theorem minimal (P : Subgroup K → Prop) (h : P ⊤) :
    ∃ H : Subgroup K, IsClosed (H : Set K) ∧ P H ∧
      ∀ J : Subgroup K, IsClosed (J : Set K) → P J → J ≤ H → H ≤ J := by
  classical
  obtain ⟨H,hc,hp,hm⟩ := first ρ P h
  obtain ⟨F,hF⟩ := tests ρ H hc
  let T (J : Subgroup K) := F.filter fun f => f.val ∈ J
  let D (n : ℕ) := ∃ L : Subgroup K, IsClosed (L : Set K) ∧ P L ∧ L ≤ H ∧ (T L).card = n
  have hd : ∃ n, D n := ⟨_,H,hc,hp,le_rfl,rfl⟩
  obtain ⟨L,hl,hq,hh,he⟩ := Nat.find_spec hd
  refine ⟨L,hl,hq,fun J hj ht hsub => ?_⟩
  have hjh := hsub.trans hh
  have hle : T J ⊆ T L := by
    intro f hf
    obtain ⟨hf,hx⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨hf,hsub hx⟩
  have he' : T J = T L := Finset.eq_of_subset_of_card_le hle (by
    rw [he]
    exact Nat.find_min' hd ⟨J,hj,ht,hjh,rfl⟩)
  apply hF J hj (hm J hj ht hjh) L hsub hh
  intro f hf hx
  have hf' : f ∈ T J := he'.symm ▸ (show f ∈ T L from Finset.mem_filter.mpr ⟨hf,hx⟩)
  exact (Finset.mem_filter.mp hf').2

end Reduction

end Katznelson.Lifting
end
