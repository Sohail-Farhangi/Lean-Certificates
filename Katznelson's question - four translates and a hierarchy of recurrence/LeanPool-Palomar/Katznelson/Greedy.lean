module
public import Katznelson.Round

/-! Packing in the torus gives a small set of coordinates that
approximates every single-axis change. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

variable {ι : Type} {d n : ℕ} {δ : ℝ}

theorem greedy (c : Target d → Fin n) (h : ∀ x y, c x = c y → ‖x-y‖ < δ)
    (G : Finset ι → AddSubgroup (Target d)) (hG : Monotone G) :
    ∃ T : Finset ι, T.card ≤ n ∧ ∀ i, ∀ x ∈ G {i}, CloseTo (G T) δ x := by
  classical
  by_contra! hn
  have build (k : ℕ) (hk : k ≤ n+1) :
      ∃ T : Finset ι, T.card ≤ k ∧ ∃ U : Finset (Fin n), U.card = k ∧
        ∀ u ∈ U, ∃ x ∈ G T, c x = u := by
    induction k with
    | zero => exact ⟨∅,by simp,∅,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨T,hT,U,hU,hu⟩ := ih (by omega)
      obtain ⟨i,x,hx,he⟩ := hn T (by omega)
      have hf : c x ∉ U := by
        intro hm
        obtain ⟨y,hy,hy'⟩ := hu _ hm
        exact he ⟨y,hy,(h x y hy'.symm).le⟩
      refine ⟨insert i T,(card_insert_le _ _).trans (by omega),insert (c x) U,
        by rw [card_insert_of_notMem hf,hU],?_⟩
      intro u hum
      rcases mem_insert.mp hum with rfl | hum
      · exact ⟨x,hG (by simp : ({i} : Finset ι) ⊆ insert i T) hx,rfl⟩
      obtain ⟨y,hy,he'⟩ := hu u hum
      exact ⟨y,hG (subset_insert _ _) hy,he'⟩
  obtain ⟨_,_,U,hU,_⟩ := build (n+1) le_rfl
  have ht := card_le_univ U
  rw [hU,Fintype.card_fin] at ht
  omega

end Katznelson.FiniteRotation
end
