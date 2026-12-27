module
public import Revision.ELimits
public import Revision.ECut

/-! Finite consecutive unions in a decreasing filtration. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


variable {X : Type} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A B : Set X} {δ : ℝ}

def run (D : ℕ → Set X) : ℕ → ℕ → Set X
  | i, 0 => D i
  | i, k+1 => D i ∪ run D (i+1) k

variable {D : ℕ → Set X}

omit mX in
theorem run_iff {i k : ℕ} {x : X} :
    x ∈ run D i k ↔ ∃ j, i ≤ j ∧ j ≤ i+k ∧ x ∈ D j := by
  induction k generalizing i with
  | zero =>
    simp only [run,add_zero]
    exact ⟨fun h => ⟨i,le_rfl,le_rfl,h⟩,by rintro ⟨j,h,g,h'⟩; rwa [le_antisymm h g]⟩
  | succ k ih =>
    rw [run,Set.mem_union,ih]
    grind

omit mX in
theorem windows (i : ℕ) : Monotone (run D i) := by
  intro k l h x hx
  obtain ⟨j,hj,hj',hh⟩ := run_iff.mp hx
  exact run_iff.mpr ⟨j,hj,by omega,hh⟩

def rest (D : ℕ → Set X) (i : ℕ) := ⋃ k, run D i k

omit mX in
theorem rest_iff {i : ℕ} {x : X} :
    x ∈ rest D i ↔ ∃ j, i ≤ j ∧ x ∈ D j := by
  simp only [rest,Set.mem_iUnion,run_iff]
  constructor
  · rintro ⟨k,j,h,_,hj⟩; exact ⟨j,h,hj⟩
  rintro ⟨j,h,hj⟩
  exact ⟨j,j,h,by omega,hj⟩

omit mX in
theorem decreasing : Antitone (rest D) := by
  intro i j h x hx
  obtain ⟨k,hk,hh⟩ := rest_iff.mp hx
  exact rest_iff.mpr ⟨k,h.trans hk,hh⟩

end Katznelson.TailBound
end
