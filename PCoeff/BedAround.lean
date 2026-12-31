module

public import PCoeff.BedCenter

/-! # Outside the centers all prescribed letters are ordinary -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open PMix.Schedule Finset Real
open scoped Classical
namespace Beds
variable {L D : ℕ → ℕ} {C : ℕ} {δ : ℝ} {R : Set (ℕ × ℕ)} {q p : ℕ × ℕ} {i j m n : ℕ}

variable {β : Type} {Q : ℕ → ℕ} (b : β) (Y : ℤ → β)


variable (T : Layout (length Q) δ C D R)

theorem alternatives (Q D : ℕ → ℕ) (R : Set (ℕ × ℕ)) {U : Set β} (hb : b ∈ U) (hy : ∀ t : ℤ, t ≠ 0 → Y t ∈ U) (j : ℕ) :
    insertions b Y Q D R j = none ∨
      (∃ a ∈ U, insertions b Y Q D R j = some a) ∨ ∃ i, j = center Q D i := by
  unfold insertions
  rcases at_cases (pattern b Y Q) (length Q) D R j with h | ⟨⟨i,q⟩,hr,h⟩
  · exact Or.inl h
  right
  rw [h]
  by_cases he : q = 0
  · subst q
    have ha := hr.2.1
    simp only [pattern,start,zero_mul,add_zero,ite_true] at ha ⊢
    by_cases hj : ((j-D i/2 : ℕ):ℤ) - Q i = 0
    · right; exact ⟨i,by unfold center; omega⟩
    exact Or.inl ⟨_,hy _ hj,rfl⟩
  left
  exact ⟨b,hb,by simp [pattern,he]⟩

include T in
theorem around_center (t : ℤ) :
    ∀ᶠ j : ℕ in atTop, (∃ i, j = center Q D i) →
      insertions b Y Q D R (((j:ℤ)+t).toNat) = some (Y t) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (centered b Y T t)
  obtain ⟨n,hn⟩ := ((Set.finite_Iio m).image (center Q D)).bddAbove
  filter_upwards [eventually_gt_atTop n] with j hj
  rintro ⟨i,rfl⟩
  apply hm
  by_contra! he
  exact hj.not_ge (hn (Set.mem_image_of_mem _ he))

end Beds

end PMix.Fixed
