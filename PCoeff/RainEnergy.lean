module

public import PCoeff.RainUnique
public import PCoeff.RainSwap

/-! # A matching of the same cost as the ordered matching is identical -/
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


theorem still (hp : Function.Injective P) (hq : Function.Injective Q)
    {τ : Equiv.Perm (Fin n)} (hh : Aligned P (Q ∘ σ)) (he : work P Q τ = work P Q σ) :
    τ = σ := by
  obtain ⟨ρ,_,hρ⟩ := Finset.exists_min_image Finset.univ (work P Q)
    (Finset.univ_nonempty)
  have hmin : ∀ γ, work P Q ρ ≤ work P Q γ := fun _ ↦ hρ _ (Finset.mem_univ _)
  obtain rfl := unique hp hq hh (best hmin)
  exact unique hp hq (best fun γ ↦ he.le.trans (hmin γ)) hh

end Rain
end Harbor
end RankBand
end PMix.Fixed
