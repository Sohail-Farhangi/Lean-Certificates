module

public import PCoeff.DeckRead

/-! # At most two choices per position in the segmentation record -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

namespace Pack
variable (D : Pack G C ρ n ι η)

def shapes (m : ℕ) : Finset (List Bool) :=
  Finset.univ.image (List.ofFn : Word Bool m → List Bool)

theorem shapes_card (m : ℕ) : (shapes m).card ≤ 2^m := by
  apply Finset.card_image_le.trans
  simp

theorem shapes_mem {w : List Bool} (h : w.length = m) : w ∈ shapes m := by
  subst m
  exact Finset.mem_image.mpr ⟨w.get,Finset.mem_univ _,List.ofFn_get _⟩

theorem by_shapes {β : Type*} (s : Finset β) (f : β → List Bool) (g : β → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hf : ∀ i ∈ s, (f i).length = m) {L : ℝ} (hl : 0 ≤ L)
    (he : ∀ a, ∑ i ∈ s.filter (fun v ↦ f v = a), g i ≤ L) :
    ∑ i ∈ s, g i ≤ 2^m * L := by
  calc
    _ ≤ ∑ a ∈ shapes m, ∑ i ∈ s.filter (fun v ↦ f v = a), g i := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      simpa only [ite_true,eq_self] using Finset.single_le_sum
        (f := fun a ↦ if f i = a then g i else 0)
        (fun _ _ ↦ by split; exact hg i; exact le_rfl) (shapes_mem (hf i hi))
    _ ≤ ∑ _a ∈ shapes m, L := Finset.sum_le_sum fun a _ ↦ he a
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast shapes_card m) hl

end Pack

end Deck

end PMix.Fixed
