module

public import PCoeff.RankMarch

/-! # The cyclic conjugate of a pairing at equal starting ranks -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Rain
variable {F G : Set ℝ}

open Prism.Hinge.Rank
variable {P Q : Fin (n+1) → ℝ} {σ : Equiv.Perm (Fin (n+1))}


def cycle (σ : Equiv.Perm (Fin (n+1))) : Equiv.Perm (Fin (n+1)) :=
  ((finRotate _).trans σ).trans (finRotate _).symm

theorem cycle_next (σ : Equiv.Perm (Fin (n+1))) (i) :
    finRotate _ (cycle σ i) = σ (finRotate _ i) := by simp [cycle]

theorem march (h : March T P d) (i : Fin (n+1)) :
    (T ∘ P) i = P (finRotate _ i) - (if finRotate _ i = 0 then d else 0) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa [wrapping] using h.2
  · simpa [following] using h.1 j

theorem cyclic_deficit (hp : March T P d) (hq : March T Q d) (hs : σ 0 = 0) (i) :
    (T ∘ Q) (cycle σ i) - (T ∘ P) i =
      Q (σ (finRotate _ i)) - P (finRotate _ i) := by
  have he (j) : σ j = 0 ↔ j = 0 := by exact ⟨fun e ↦ σ.injective (e.trans hs.symm),fun e ↦ e.symm ▸ hs⟩
  simp only [march hp,march hq,cycle_next,he,sub_sub_sub_cancel_right]

end Rain
end Harbor
end RankBand
end PMix.Fixed
