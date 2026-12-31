module

public import PCoeff.RankLoop

/-! # Monotonicity of the weighted score for nested success sets -/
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

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}

variable {X Y : Fin k → ℝ}

variable {N : ℕ} {L : Fin (N+1) → ℝ} {D : Fin (n+1) → Fin k} {E : Fin (N+1) → Fin k}

variable {φ : Fin (N+1) ≃ Fin (n+1) × Fin m}


theorem weight_mono (hz : z ∈ cone p) (h : F ⊆ G) :
    weight p x z F ≤ weight p x z G := by
  have ht (A : List (Fin k)) (y : Fin k → ℝ) (hy : ∀ i, 0 ≤ y i) :
      tally F A x y ≤ tally G A x y := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hy i)
    exact measureReal_mono (Set.inter_subset_inter h (Set.Subset.refl _))
      (measure_ne_top_of_subset Set.inter_subset_right (by simp [piece]))
  exact add_le_add (ht _ _ hz.1) (ht _ _ hz.2)

end Rank

end Hinge

end Prism
end PMix.Fixed
