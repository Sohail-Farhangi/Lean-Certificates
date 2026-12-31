module

public import PCoeff.BedRuns

/-! # Inserting an expanding two-sided target into the first runs -/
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


def length (Q : ℕ → ℕ) (i : ℕ) := 2*Q i

def pattern (Q : ℕ → ℕ) (p : ℕ × ℕ) (n : ℕ) :=
  if p.2 = 0 then Y ((n:ℤ)-Q p.1) else b

def insertions (Q D : ℕ → ℕ) (R : Set (ℕ × ℕ)) :=
  atRun (length Q) D R (pattern b Y Q)

def palette := insert b (Set.range Y)

theorem palette_range (Q D : ℕ → ℕ) (R : Set (ℕ × ℕ)) :
    Set.range (insertions b Y Q D R) ⊆ insert none (some '' palette b Y) := by
  rintro _ ⟨j,rfl⟩
  unfold insertions
  rcases at_cases (pattern b Y Q) (length Q) D R j with h | ⟨q,_,h⟩
  · rw [h]; exact Set.mem_insert _ _
  rw [h]
  apply Or.inr
  apply Set.mem_image_of_mem
  unfold pattern
  split
  · exact Or.inr ⟨_,rfl⟩
  exact Set.mem_insert _ _

theorem finite_range (h : (Set.range Y).Finite) (Q D : ℕ → ℕ) (R : Set (ℕ × ℕ)) :
    (Set.range (insertions b Y Q D R)).Finite :=
  (((h.insert b).image some).insert none).subset (palette_range b Y Q D R)

end Beds

end PMix.Fixed
