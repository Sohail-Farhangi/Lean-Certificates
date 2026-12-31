module

public import PCoeff.RankSample
public import PCoeff.RankRead

/-! # Uniqueness of an ordered matching with a fixed first array -/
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
variable {P Q : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}


theorem unique (hp : Function.Injective P) (hq : Function.Injective Q)
    {τ : Equiv.Perm (Fin n)} (hh : Aligned P (Q ∘ σ)) (hg : Aligned P (Q ∘ τ)) :
    σ = τ := by
  have ht (t) : ∑ i, below t ((Q ∘ σ) i) = ∑ i, below t ((Q ∘ τ) i) :=
    (Equiv.sum_comp σ (fun i ↦ below t (Q i))).trans
      (Equiv.sum_comp τ (fun i ↦ below t (Q i))).symm
  apply Equiv.ext
  intro i
  exact hq (le_antisymm (read hp hg hh (fun t ↦ (ht t).ge) i)
    (read hp hh hg (fun t ↦ (ht t).le) i))

end Rain
end Harbor
end RankBand
end PMix.Fixed
