module

public import PCoeff.BarRate

/-! # Monotone coupling of two finite columns -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}


def Aligned (f g : Fin n → ℝ) : Prop := ∀ i j, f i < f j → g i ≤ g j

theorem sorted (f g : Fin n → ℝ) : ∃ σ : Equiv.Perm (Fin n), Aligned f (g ∘ σ) := by
  refine ⟨(Tuple.sort f).symm.trans (Tuple.sort g),fun i j hij ↦ ?_⟩
  apply Tuple.monotone_sort g
  by_contra! h
  have he := Tuple.monotone_sort f h.le
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at he
  exact hij.not_ge he

end Rank

end Hinge

end Prism
end PMix.Fixed
