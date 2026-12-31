module

public import PCoeff.HarborWalk
public import PCoeff.TraverseMass

/-! # The true unweighted error on an earlier section -/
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

theorem missed_bound (h : Walk p M r) (hp : p.Valid) (hw : Widths M x y)
    (hs : ∀ i, |r.jump y ⬝ᵥ f| ≤ y i) :
    missed p x (product ℝ M *ᵥ f) ≤ 2^M.length * missed r y f := by
  have he : r.jump y ⬝ᵥ f = p.jump x ⬝ᵥ product ℝ M *ᵥ f := by
    rw [(h.width_iff.mp hw).2,transport_jump h hp]
  rw [missed_eq hp hw.positive he,missed_eq (h.valid hp) (h.width_iff.mp hw).1 rfl]
  exact along h hp hw hs f

end Harbor
end RankBand
end PMix.Fixed
