module
public import Revision.XTPatterns

/-! §29. The ordinary recurrence problem is the case of translated pairs. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper.Configurations
open Finset
open Set Filter Topology Function
open TopologicalSpace

/-- For a set of positive times, all integer translates of the two-point patterns. -/
def pairs (R : Set ℕ) : Set (Finset ℤ) :=
  {F | ∃ r ∈ R, 0 < r ∧ ∃ b : ℤ, F = {b, b + (r:ℤ)}}

theorem pairs_invariant (R : Set ℕ) : invariant (pairs R) := by
  rintro _ ⟨r,hr,hn,b,rfl⟩
  refine ⟨⟨b,by simp⟩,fun c => ⟨r,hr,hn,b+c,?_⟩⟩
  simp [translate, show b+(r:ℤ)+c = b+c+r by omega]

theorem pairs_card (R : Set ℕ) : ∀ F ∈ pairs R, F.card = 2 := by
  rintro _ ⟨r,_,hn,b,rfl⟩
  exact Finset.card_pair (by omega)

theorem pairs_iff {X : Type} [TopologicalSpace X] (T : System X) (R : Set ℕ) :
    Good (pairs R) T ↔ T.Recurrent R := by
  constructor
  · intro h U hu hn
    obtain ⟨_,⟨r,hr,hpos,b,rfl⟩,x,hx⟩ := h U hu hn
    refine ⟨r,hr,hpos,T b x,hx b (by simp),?_⟩
    rw [← T.add, add_comm]
    exact hx _ (by simp)
  · intro h U hu hn
    obtain ⟨r,hr,hpos,x,hx,h'⟩ := h U hu hn
    refine ⟨_,⟨r,hr,hpos,0,rfl⟩,x,?_⟩
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,zero_add] at hi
    rcases hi with rfl | rfl
    · rwa [T.zero]
    · exact h'

end Katznelson.Paper.Configurations
end
