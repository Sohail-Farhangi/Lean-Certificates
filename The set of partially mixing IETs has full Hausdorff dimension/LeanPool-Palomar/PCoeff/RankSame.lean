module

public import PCoeff.RankPiece

/-! # Letter sums and their visit vectors -/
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


def Same (A' B' : Fin n → Fin k) :=
  ∀ w : Fin k → ℝ, ∑ i, w (A' i) = ∑ i, w (B' i)

theorem tally_eq (U : List (Fin k)) (w : Fin k → ℝ) :
    w ⬝ᵥ vector U = (U.map w).sum := by
  induction U with
  | nil => simp [vector,dotProduct]
  | cons i U ih => rw [cons_vector,vector_one,dotProduct_add,dotProduct_single_one,ih]; rfl

theorem same (he : vector (List.ofFn A') = vector (List.ofFn B')) : Same A' B' := by
  intro w
  have hh := congrArg (fun v ↦ w ⬝ᵥ v) he
  simpa only [tally_eq,List.map_ofFn,List.sum_ofFn,Function.comp_apply] using hh

theorem Same.permute (h : Same A' B') (σ : Equiv.Perm (Fin n)) : Same A' (B' ∘ σ) := by
  intro w
  rw [h w]
  exact (Equiv.sum_comp σ (fun i ↦ w (B' i))).symm

end Rank

end Hinge

end Prism
end PMix.Fixed
