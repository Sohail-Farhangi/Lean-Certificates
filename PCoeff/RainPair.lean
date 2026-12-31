module

public import PCoeff.RainEnergy
public import PCoeff.RainCycle
public import PCoeff.RankImage

/-! # Two equally ordered matchings of orbit samples after one step -/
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


theorem pairing (hp : p.Valid) (hx : ∀ i, 0 < x i) (hs : σ 0 = 0)
    (hP : March (p.iet x) P d) (hQ : March (p.iet x) Q d)
    (hi : Function.Injective (p.iet x ∘ P)) (hj : Function.Injective (p.iet x ∘ Q))
    {D : Fin (n+1) → Fin k} (ht : Aligned P (Q ∘ σ))
    (ha : ∀ i, P i ∈ piece p.top x (D i)) (hb : ∀ i, (Q ∘ σ) i ∈ piece p.top x (D i)) :
    cycle σ = σ := by
  have he : work (p.iet x ∘ P) (p.iet x ∘ Q) (cycle σ) = work P Q σ := by
    unfold work
    simp only [cyclic_deficit hP hQ hs]
    exact Equiv.sum_comp (finRotate _) (fun i ↦ (Q (σ i) - P i)^2)
  refine still hi hj (aligned_out hp hx ha hb ht) (he.trans ?_)
  apply Finset.sum_congr rfl
  intro i _
  have hn := step_diff hp hx (ha i) (hb i)
  simp only [Function.comp_apply] at hn ⊢
  rw [hn]

end Rain
end Harbor
end RankBand
end PMix.Fixed
