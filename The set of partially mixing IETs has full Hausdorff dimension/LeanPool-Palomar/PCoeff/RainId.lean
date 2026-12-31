module

public import PCoeff.RainCycle

/-! # A pairing fixing zero and commuting with the cycle is trivial -/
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


theorem cycle_id (hs : σ 0 = 0) (hc : cycle σ = σ) : ∀ i, σ i = i := by
  intro i
  induction i using Fin.induction with
  | zero => exact hs
  | succ j ih =>
    have h := cycle_next σ j.castSucc
    rw [hc,ih,following] at h
    exact h.symm

end Rain
end Harbor
end RankBand
end PMix.Fixed
