module
public import Revision.XKNormal
public import Revision.XKCut

/-! Differences along another face direction increase the required support. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
variable {G I : Type} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
    (S : Tower G) (r : ℕ)

theorem delta_belongs {F : Finset I} (j : I) {f} (hf : f ∈ cube S r F) :
    f * (cut j f)⁻¹ ∈ cube S r (insert j F) := by
  have hh : cube S r F ≤ suitable (cube S r (insert j F)) (cut j) := by
    apply deck_le
    intro i hi a ha
    refine ⟨normal_face S r _ _ (Finset.subset_insert j F)
      (inside_deck (cubePiece S) hi ha),?_⟩
    obtain ⟨b,hb,rfl⟩ := ha
    by_cases h : j ∈ i.2
    · rw [cut_of_mem _ _ _ h,inv_one,mul_one]
      obtain ⟨_,hm,hr⟩ := (index_mem S r _ i).mp hi
      exact on_piece S r hb (Finset.insert_subset h hm) hr
    rw [cut_of_notMem _ _ _ h,mul_inv_cancel]
    exact one_mem _
  exact (hh hf).2


end Katznelson.RightGroup
end
