module

public import PCoeff.BackStill

/-! # Which old tower owns the contact at a concatenation? -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}

namespace Back


theorem join (h : Walk p l r) (hp : p.Valid) (hw : Widths l x v)
    (hr : Report p r l x v τ K d) (ht : ∀ i, height p (product ℝ l *ᵥ τ) i ≤ K)
    (h₀ : 0 < b) (h₁ : b ≤ height r τ i + height r τ j)
    (h₂ : b = corner r τ i) (h₃ : b = height r τ i + corner r τ j)
    (h₄ : ∀ a ∈ strip q.top y e.loser d,
      a ∈ strip r.top v i d ∧ r.iet v a ∈ strip r.top v j d)
    (h₅ : (itinerary (l++[e]) e.loser).length =
      (itinerary l i).length + (itinerary l j).length) :
    ∃ m < (itinerary (l++[e]) e.loser).length,
      Signal p q x y e.loser d m ∧ b ≤ ((m:ℝ)+1)*K := by
  rw [h₅]
  by_cases hc : b ≤ height r τ i
  · obtain ⟨m,hm,ha,hb⟩ := hr i (h₂ ▸ h₀) (h₂ ▸ hc)
    exact ⟨m,by omega,fun a hu ↦ ha a (h₄ a hu).1,h₂.trans_le hb⟩
  obtain ⟨m,hm,ha,hb⟩ := hr j (by linarith) (by linarith)
  refine ⟨m+(itinerary l i).length,by omega,?_,?_⟩
  · intro a hu
    rw [Function.iterate_add_apply,ending (read_letter h hp hw (h₄ a hu).1.1)]
    exact ha _ (h₄ a hu).2
  rw [Nat.cast_add]
  linarith only [hb,h₃,scale_height h hp ht i]

end Back

end Tide
end RankBand
end PMix.Fixed
