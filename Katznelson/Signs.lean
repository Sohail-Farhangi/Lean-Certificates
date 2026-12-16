module
public import Katznelson.Cube

@[expose] public section
noncomputable section
namespace Katznelson.Cubical
open Finset Hamming

open Classical
variable {r : ℕ} {ε a : ℝ} {f : Space r → Fin r → ℝ}

/-- Coordinates with a definite sign somewhere on a small face. -/
def seen (a : ℝ) (f : Space r → Fin r → ℝ) (l : List (Space r)) :=
  univ.filter fun i => ∃ x ∈ l, a ≤ |f x i|

def orient (a : ℝ) (f : Space r → Fin r → ℝ) (l : List (Space r)) (i : Fin r) : ZMod 2 :=
  if ∃ x ∈ l, a ≤ f x i then 0 else 1

def flag (a : ℝ) (f : Space r → Fin r → ℝ) (l : List (Space r)) : ZMod 2 :=
  if h : (seen a f l).Nonempty then orient a f l ((seen a f l).min' h) else 0

theorem seen_mono {u l : List (Space r)} (h : List.Sublist u l) :
    seen a f u ⊆ seen a f l := by
  intro j hj
  obtain ⟨x,hx,hh⟩ := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _,x,h.subset hx,hh⟩

theorem seen_flip (ho : ∀ x, f (-x) = -f x) (l : List (Space r)) (t : ZMod 2) :
    seen a f ((axis r).sh t l) = seen a f l := by
  by_cases ht : t = 0
  · subst t; simp
  ext i
  simp only [seen,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact ⟨z,hz,by simpa [axis,ht,ho] using h⟩
  rintro ⟨x,hx,h⟩
  exact ⟨(axis r).S t x,List.mem_map.mpr ⟨x,hx,rfl⟩,by simpa [axis,ht,ho] using h⟩

def Coherent (a : ℝ) (f : Space r → Fin r → ℝ) (l : List (Space r)) : Prop :=
  ∀ i, (∃ x ∈ l, a ≤ f x i) → (∃ y ∈ l, f y i ≤ -a) → False

theorem either_sign {l : List (Space r)} {i : Fin r} (hi : i ∈ seen a f l) :
    (∃ x ∈ l, a ≤ f x i) ∨ ∃ y ∈ l, f y i ≤ -a := by
  obtain ⟨x,hx,hh⟩ := (mem_filter.mp hi).2
  rcases le_abs.mp hh with h|h
  · exact Or.inl ⟨x,hx,h⟩
  exact Or.inr ⟨x,hx,by linarith⟩

end Katznelson.Cubical
end
