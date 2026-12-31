module

public import PCoeff.LayerOut

/-! # A monotone relabeling of the orbit is rigid away from the closing interval -/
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


theorem compare (hL : March T L b) (hb : 0 ≤ b) (σ ψ : Equiv.Perm (Fin (N+1)))
    {F : Fin (N+1) → ℝ} (hi : Function.Injective F)
    (h₁ : Aligned F ((L ∘ σ) ∘ ψ)) (h₂ : Aligned F (T ∘ (L ∘ σ))) :
    ∀ i, T (L (σ i)) ≤ L (σ (ψ i)) ∧
      (L (σ (ψ i)) ∉ Icc (L 0-b) (L 0) → T (L (σ i)) = L (σ (ψ i))) := by
  have h : ∀ i, T (L (σ i)) ≤ L (σ (ψ i)) := by
    refine read hi h₁ h₂ (fun t ↦ ?_)
    change ∑ j, below t (L (σ (ψ j))) ≤ ∑ j, below t (T (L (σ j)))
    rw [Equiv.sum_comp ψ (fun j ↦ below t (L (σ j))),
      Equiv.sum_comp σ (fun j ↦ below t (L j)),
      Equiv.sum_comp σ (fun j ↦ below t (T (L j))),
      ← Equiv.sum_comp (finRotate (N+1)) (fun j ↦ below t (L j))]
    exact Finset.sum_le_sum fun j _ ↦ below_anti _ (hL.bounds hb j).1
  intro i
  refine ⟨h i,outside (g:=(L ∘ σ) ∘ ψ) (h:=T ∘ (L ∘ σ)) h (fun t ht ↦ ?_) i⟩
  change ∑ j, below t (T (L (σ j))) = ∑ j, below t (L (σ (ψ j)))
  rw [Equiv.sum_comp ψ (fun j ↦ below t (L (σ j))),
    Equiv.sum_comp σ (fun j ↦ below t (L j)),
    Equiv.sum_comp σ (fun j ↦ below t (T (L j)))]
  exact hL.sum_eq hb t ht

end Rank

end Hinge

end Prism
end PMix.Fixed
