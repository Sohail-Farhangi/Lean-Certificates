module

public import PCoeff.RankImage
public import PCoeff.RankDeck

/-! # Interpolation in an itinerary interval -/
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

theorem interpolate (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (h₁ : follows p x U a s) (h₂ : follows p x U b t) (ha : a ≤ c) (hb : c ≤ b) :
    follows p x U c (s + (c-a)) := by
  induction U generalizing a b c with
  | nil =>
    rw [follows] at h₁ ⊢
    linarith
  | cons i U ih =>
    rw [follows] at h₁ h₂ ⊢
    have hc : c ∈ piece p.top x i := ⟨h₁.1.1.trans ha,hb.trans_lt h₂.1.2⟩
    have h₃ := step_diff hp hx h₁.1 hc
    have h₄ := step_diff hp hx hc h₂.1
    exact ⟨hc,by rw [← h₃]; exact ih h₁.2 h₂.2 (by linarith) (by linarith)⟩

end Rain
end Harbor
end RankBand
end PMix.Fixed
