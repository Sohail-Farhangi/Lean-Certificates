module

public import PCoeff.TwinMean

/-! # An elementary separated points bound -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Dock

theorem separated_card {α : Type*} (E : Finset α) (q : α → ℝ) {δ R : ℝ} (hδ : 0 < δ)
    (hR : 0 ≤ R) (h : ∀ x ∈ E, 0 ≤ q x ∧ q x + δ ≤ R)
    (hs : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → q x + δ ≤ q y ∨ q y + δ ≤ q x) :
    (E.card : ℝ) * δ ≤ R := by
  classical
  induction E using Finset.strongInductionOn generalizing R with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with he|he
    · simpa [he] using hR
    obtain ⟨a,ha,hmax⟩ := E.exists_max_image q he
    have hh := ih (E.erase a) (Finset.erase_ssubset ha) (h a ha).1 (by
      intro x hx
      obtain ⟨hn,hx⟩ := Finset.mem_erase.mp hx
      refine ⟨(h x hx).1, (hs x hx a ha hn).resolve_right ?_⟩
      linarith [hmax x hx]) (fun x hx y hy ↦ hs x (Finset.mem_of_mem_erase hx) y
        (Finset.mem_of_mem_erase hy))
    rw [← Finset.card_erase_add_one ha,Nat.cast_add,Nat.cast_one]
    linarith [(h a ha).2]

end Dock
end PMix.Fixed
