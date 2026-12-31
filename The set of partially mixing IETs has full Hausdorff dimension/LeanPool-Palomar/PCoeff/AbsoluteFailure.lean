module

public import PCoeff.AbsoluteSupport
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # A finite set of linear tests for a complete support -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}


def represented (p : Rows (Fin k)) (s : Finset (Fin k)) : Submodule ℝ (Fin k → ℝ) where
  carrier := {x | ∃ y, Within s y ∧ row p y = row p x}
  add_mem' := by
    rintro x y ⟨z,hz,he⟩ ⟨t,ht,hf⟩
    refine ⟨z+t,fun i hi ↦ by simp [hz i hi,ht i hi],?_⟩
    rw [map_add,map_add,he,hf]
  zero_mem' := ⟨0,fun _ _ ↦ rfl,rfl⟩
  smul_mem' := by
    rintro a x ⟨z,hz,he⟩
    exact ⟨a • z,fun i hi ↦ by simp [hz i hi],by rw [map_smul,map_smul,he]⟩

theorem obstruction (p : Rows (Fin k)) (s : Finset (Fin k)) :
    ∃ F : (Fin k → ℝ) →ₗ[ℝ] ℝ, ¬Complete p s →
      F ≠ 0 ∧ ∀ x ∈ represented p s, F x = 0 := by
  by_cases h : Complete p s
  · exact ⟨0,fun hh ↦ (hh h).elim⟩
  have hn : ∃ x, x ∉ represented p s := by
    by_contra! hh
    exact h hh
  obtain ⟨x,hx⟩ := hn
  obtain ⟨F,hF,he⟩ := Submodule.exists_le_ker_of_notMem hx
  exact ⟨F,fun _ ↦ ⟨fun hz ↦ hF (by rw [hz]; rfl),fun _ hy ↦ he hy⟩⟩

end Absolute

end PMix.Fixed
