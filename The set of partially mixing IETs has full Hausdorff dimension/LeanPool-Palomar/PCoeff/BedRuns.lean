module

public import PCoeff.BedLayout

/-! # Identifying the unique run containing a position -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open PMix.Schedule Finset Real
open scoped Classical
namespace Beds
variable {L D : ℕ → ℕ} {C : ℕ} {δ : ℝ} {R : Set (ℕ × ℕ)} {q p : ℕ × ℕ} {i j m n : ℕ}


variable (T : Layout L δ C D R)

def OnRun (L D : ℕ → ℕ) (R : Set (ℕ × ℕ)) (q : ℕ × ℕ) (j : ℕ) :=
  q ∈ R ∧ start D q ≤ j ∧ j < start D q + L q.1

include T in
theorem unique (h : OnRun L D R p j) (g : OnRun L D R q j) : p = q := by
  by_contra hn
  have he := T.separated h.1 g.1 hn
  unfold Separated at he
  obtain ⟨_,h₁,h₂⟩ := h
  obtain ⟨_,g₁,g₂⟩ := g
  omega

def atRun {β : Type} (L D : ℕ → ℕ) (R : Set (ℕ × ℕ))
    (f : ℕ × ℕ → ℕ → β) (j : ℕ) : Option β :=
  if h : forced L D R j then some (f h.choose (j - start D h.choose)) else none


variable {β : Type} (f : ℕ × ℕ → ℕ → β)

include T in
theorem at_of_run (h : OnRun L D R q j) :
    atRun L D R f j = some (f q (j-start D q)) := by
  have he : forced L D R j := ⟨q,h⟩
  rw [atRun,dite_eq_left he,unique T (show OnRun L D R _ j from he.choose_spec) h]

theorem at_cases (L D : ℕ → ℕ) (R : Set (ℕ × ℕ)) (j : ℕ) :
    atRun L D R f j = none ∨ ∃ q, OnRun L D R q j ∧
      atRun L D R f j = some (f q (j-start D q)) := by
  unfold atRun
  split
  · rename_i h
    exact Or.inr ⟨_,h.choose_spec,rfl⟩
  exact Or.inl rfl

end Beds

end PMix.Fixed
