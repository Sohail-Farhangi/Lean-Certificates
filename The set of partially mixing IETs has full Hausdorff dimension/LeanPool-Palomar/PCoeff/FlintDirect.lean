module

public import PCoeff.ArcOne
public import PCoeff.ShapeFlip

/-! # A signed horizontal coefficient vector directs every visited letter -/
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

namespace Flint
open Prism.Hinge.Strand Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


open Prism.Shape

def Directed (p : Rows (Fin k)) (x : Fin k → ℝ) (U : List (Fin k)) : Prop :=
  (∀ j ∈ U, 0 ≤ p.jump x j) ∨ (∀ j ∈ U, p.jump x j ≤ 0)

theorem directed (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (hc : height p (vector U-f) = 0)
    (hh : (∀ j, 0 ≤ height p f j) ∨ (∀ j, height p f j ≤ 0)) : Directed p x U := by
  have he : height p (vector U) = height p f := by
    change row p (vector U-f) = 0 at hc
    rwa [map_sub,sub_eq_zero] at hc
  rw [← he] at hh
  rcases hh with h|h
  · exact Or.inl fun j hj ↦ Arc.right hp hx (Prism.Hinge.counts_nn U) h (Arc.hit _ hj)
  right
  intro j hj
  have hs : ∀ l, 0 ≤ height (turn p) (vector U) l := by
    intro l
    rw [height_turn,Pi.neg_apply]
    exact neg_nonneg.mpr (h l)
  have ht := Arc.right (valid_turn hp) hx (Prism.Hinge.counts_nn U) hs (Arc.hit _ hj)
  change 0 ≤ position p.top x j - position p.bottom x j at ht
  exact sub_nonpos.mpr (sub_nonneg.mp ht)

end Flint
end Harbor
end RankBand
end PMix.Fixed
