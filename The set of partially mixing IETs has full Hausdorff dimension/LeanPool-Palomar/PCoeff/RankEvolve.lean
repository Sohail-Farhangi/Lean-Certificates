module

public import PCoeff.RankRoll
public import PCoeff.RankImage
public import PCoeff.RankAlign

/-! # Comparing the shifted order statistics -/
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


theorem March.ranks (h : March T P d) (hg : Gap P a) (hd : 0 ≤ d) (ha : d < a)
    (hQ : March T Q d) {σ : Equiv.Perm (Fin (n+1))}
    (hc : Aligned P (Q ∘ σ)) (ht : Aligned (T ∘ P) (T ∘ (Q ∘ σ))) :
    ∀ i, T (Q (σ i)) ≤ Q (σ (finRotate _ i)) := by
  have hm : Aligned (T ∘ P) ((Q ∘ σ) ∘ finRotate _) :=
    fun i j hij ↦ hc _ _ ((h.order hg hd ha i j).mp hij)
  refine read (h.out_inj hg hd ha) hm ht (fun t ↦ ?_)
  change ∑ j, below t (Q (σ (finRotate _ j))) ≤ ∑ j, below t (T (Q (σ j)))
  rw [Equiv.sum_comp (finRotate (n+1)) (fun j ↦ below t (Q (σ j))),
    Equiv.sum_comp σ (fun j ↦ below t (Q j)),
    Equiv.sum_comp σ (fun j ↦ below t (T (Q j))),
    ← Equiv.sum_comp (finRotate (n+1)) (fun j ↦ below t (Q j))]
  exact Finset.sum_le_sum fun j _ ↦ below_anti _ (hQ.bounds hd j).1

end Rank

end Hinge

end Prism
end PMix.Fixed
