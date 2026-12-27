module
public import Revision.XKZVotes

/-! Once the guard offsets have been fixed, choose one fixed mask for
all positions of the remaining window. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

open Hamming
variable {m L d : ℕ}

theorem margin (s : Finset ℤ) (read : ℤ → Word m 2)
    (hm : (4*(2*d)+1)^2 * L^2 ≤ m/2+1) :
    ∃ (mask : Word m 2) (F : Finset ℤ), F ⊆ s ∧
      (s.card - F.card) * L ≤ s.card ∧
      ∀ x ∈ F, (2*d:ℤ) < |gap (read x + mask)| := by
  obtain ⟨u,hu⟩ := small_filter s (fun x y => |gap (read x+y)| ≤ (↑(2*d:ℕ):ℤ))
    (fun i _ => few (read i) hm)
  let E := s.filter fun x => |gap (read x+u)| ≤ (↑(2*d:ℕ):ℤ)
  refine ⟨u,s \ E,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset (filter_subset _ _)]
    exact (Nat.mul_le_mul_right _ (show s.card - (s.card-E.card) ≤ E.card by omega)).trans hu
  · intro x hx
    have hx' := mem_sdiff.mp hx
    have he : ¬ |gap (read x+u)| ≤ (↑(2*d:ℕ):ℤ) :=
      fun h => hx'.2 (mem_filter.mpr ⟨hx'.1,h⟩)
    omega

end Katznelson.Correspondence.Kriz
end
