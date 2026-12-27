module
public import Revision.XKZChain
public import Revision.XKZSides

/-! Independence for the infinite set on every finite window: wait until all
the forbidden differences in the window have appeared. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

variable {ε : ℝ}

theorem windows {A : ℕ → Stage ε} (hm : Monotone (fun k => (A k).D))
    (s : Finset ℤ) :
    ∃ F ⊆ s, (1-ε) * s.card ≤ (2:ℝ)*F.card ∧ Independent (↑F) (distSet A) := by
  have hs : ∀ᶠ k in atTop, ∀ x ∈ s, ∀ y ∈ s,
      (∃ j, y-x ∈ (A j).D) → y-x ∈ (A k).D := by
    apply (eventually_all_finset _).mpr
    intro x _
    apply (eventually_all_finset _).mpr
    intro y _
    by_cases he : ∃ j, y-x ∈ (A j).D
    · obtain ⟨j,hj⟩ := he
      exact (eventually_ge_atTop j).mono fun _ h _ => hm h hj
    exact Eventually.of_forall fun _ h => False.elim (he h)
  obtain ⟨k,hk⟩ := hs.exists
  obtain ⟨F,hf,hg,hx⟩ := (A k).retain s
  refine ⟨F,hf,hg,?_⟩
  rintro n ⟨_,j,h|h⟩ _ x hu hv
  · exact hx _ hu _ hv (hk _ (hf hu) _ (hf hv) ⟨j,by simpa using h⟩)
  · exact hx _ hv _ hu (hk _ (hf hv) _ (hf hu) ⟨j,by simpa using h⟩)

end Katznelson.Correspondence.Kriz
end
