module

public import PCoeff.Volumes

/-! # Avoiding a fixed set of deleted letters -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}


def deleted (W : Window ι X) (J : Set (Word ι 1)) (i : ℕ) :=
  block W 1 i ⁻¹' J

def keep (J : Set (Word ι 1)) (n : ℕ) : Set (Word ι n) :=
  {w | ∀ i : ℕ, ∀ hi : i < n, (fun _ : Fin 1 ↦ w ⟨i,hi⟩) ∉ J}

variable (W) (J : Set (Word ι 1))

omit [MeasurableSpace X] in
theorem kept (n : ℕ) :
    block W n 0 ⁻¹' keep J n = avoid (deleted W J) n := by
  have he : ∀ (x : X) (i : ℕ) (hi : i < n),
      (fun _ : Fin 1 ↦ block W n 0 x ⟨i,hi⟩) = block W 1 i x := by
    intro x i hi
    funext a
    dsimp [block]
    congr 1
    omega
  ext x
  change (∀ i : ℕ, ∀ hi : i < n, (fun _ : Fin 1 ↦ block W n 0 x ⟨i,hi⟩) ∉ J) ↔
    (∀ i < n, block W 1 i x ∉ J)
  simp only [he]

omit [MeasurableSpace X] in
theorem first_hit (n : ℕ) :
    ∃ E : Set (Word ι (n+1)), (∀ a ∈ keep J n, ∀ b ∈ J, Fin.append a b ∈ E) ∧
      block W (n+1) 0 ⁻¹' E ⊆ avoid (deleted W J) n ∩ deleted W J n := by
  refine ⟨{w | ∃ a ∈ keep J n, ∃ b ∈ J, Fin.append a b = w},
    fun a ha b hb ↦ ⟨a,ha,b,hb,rfl⟩,?_⟩
  rw [← kept]
  rintro x ⟨a,ha,b,hb,h⟩
  have hr : Reads W.letters x 0 (Fin.append a b) := h.symm ▸ (show Reads W.letters x 0
      (block W (n+1) 0 x) from fun _ ↦ rfl)
  have hl : block W n 0 x = a := funext hr.split.1
  have hh : block W 1 n x = b := by
    have h' := hr.split.2
    rw [zero_add] at h'
    exact funext h'
  change block W n 0 x ∈ keep J n ∧ block W 1 n x ∈ J
  rwa [hl,hh,and_iff_right ha]

end Rare
end PMix.Fixed
