module
public import Revision.XQSparse

/-! Countably many relatively dense open tests can be imposed before the dilation set is selected. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

theorem simultaneous_open {X J : Type} [TopologicalSpace X] [BaireSpace X] [Countable J]
    {K : Set X} (hk : IsOpen K) (hne : K.Nonempty)
    (U : J → Set X) (ho : ∀ j, IsOpen (U j))
    (hd : ∀ j, ∀ V : Set X, IsOpen V → (V ∩ K).Nonempty → (V ∩ U j).Nonempty) :
    ∃ x ∈ K, ∀ j, x ∈ U j := by
  let W := fun j => U j ∪ (closure K)ᶜ
  have hw (j : J) : Dense (W j) := by
    rw [dense_iff_inter_open]
    intro V hv hn
    by_cases h : (V ∩ K).Nonempty
    · obtain ⟨x,hx,hu⟩ := hd j V hv h
      exact ⟨x,hx,Or.inl hu⟩
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,hx,Or.inr (fun he => h (mem_closure_iff.mp he _ hv hx))⟩
  have ha := dense_iInter_of_isOpen (fun j => (ho j).union isClosed_closure.isOpen_compl) hw
  obtain ⟨x,hx,hy⟩ := dense_iff_inter_open.mp ha K hk hne
  exact ⟨x,hx,fun j => (Set.mem_iInter.mp hy j).resolve_right (not_not.mpr (subset_closure hx))⟩


end Katznelson.Progression
end
