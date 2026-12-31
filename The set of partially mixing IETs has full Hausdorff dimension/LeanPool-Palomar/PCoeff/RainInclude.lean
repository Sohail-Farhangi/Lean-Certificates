module

public import PCoeff.RainLeft

/-! # A reversed self-rank forces inclusion of the two comparison sets -/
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


theorem inclusion (ha : T^[n+1] a = a-d) (hb : T^[n+1] b = b-d)
    (hl : a ≤ b) (h : rank T (n+1) b b < rank T (n+1) a a) :
    ahead T (n+1) a b ⊆ ahead T (n+1) (T a) (T b) := by
  intro t ht
  change rank T (n+1) b t < rank T (n+1) a t at ht
  change rank T (n+1) (T b) t < rank T (n+1) (T a) t
  rw [next_rank ha,next_rank hb,band,band]
  have he : probe t (b-d) ≤ probe t (a-d) := by
    unfold probe
    split_ifs <;> linarith
  by_cases h₀ : a < t ∧ t ≤ b
  · have hh := rank_mono T n (T a) h₀.1.le
    have hv := rank_mono T (n+1) b h₀.2
    rw [rank_succ T n a] at h ⊢
    have h₁ : probe a a = 0 := by simp [probe]
    have h₂ : probe t b = 0 := by simp [probe,h₀.2.not_gt]
    linarith only [h,hh,hv,h₁,h₂,he]
  have h₁ : probe t a = probe t b := by
    unfold probe
    push Not at h₀
    split_ifs <;> first | rfl | grind
  linarith only [he,ht,h₁]

end Rain
end Harbor
end RankBand
end PMix.Fixed
