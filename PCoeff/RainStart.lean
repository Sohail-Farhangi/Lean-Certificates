module

public import PCoeff.RankFind

/-! # The matching for equal ranks fixes the initial position -/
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


theorem start (h : Aligned (sample T (n+1) a) (sample T (n+1) b ∘ σ))
    (hi : Function.Injective (fun i : ℕ ↦ T^[i] a))
    (hj : Function.Injective (fun i : ℕ ↦ T^[i] b))
    (he : rank T (n+1) a a = rank T (n+1) b b) : σ 0 = 0 := by
  have hr := rank_equiv h (sample_inj hi _) (sample_inj hj _) 0
  change rank T (n+1) a a = _ at hr
  rw [he] at hr
  apply sample_inj hj (n+1)
  rcases lt_trichotomy (sample T (n+1) b (σ 0)) (sample T (n+1) b 0) with hl|hl|hl
  · exact False.elim ((rank_strict (T := T) (a := b) (σ 0).isLt hl).ne hr.symm)
  · exact hl
  · exact False.elim ((rank_strict (T := T) (a := b) (0 : Fin (n+1)).isLt hl).ne hr)

end Rain
end Harbor
end RankBand
end PMix.Fixed
