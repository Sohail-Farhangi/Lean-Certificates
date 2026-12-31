module

public import PCoeff.RankTower
public import PCoeff.EdgeScale
public import PCoeff.EdgeExcursion
public import PCoeff.TraversePrefix
public import PCoeff.ArcPair

/-! # Interior subwords and horizontal return coefficients -/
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


def InTower (p : Rows (Fin k)) (M : List (Arrow (Fin k))) (f : Fin k → ℝ) (i : Fin k) :=
  ∃ A U B, itinerary M i = A ++ U ++ B ∧ U ≠ [] ∧ B ≠ [] ∧ height p (vector U - f) = 0

theorem step_size (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (ha : a ∈ piece q.top y i) (he : itinerary M i = A ++ U ++ B)
    (hv : height p (vector U-f) = 0) :
    (p.iet x)^[(A++U).length] a = (p.iet x)^[A.length] a + q.jump y ⬝ᵥ undo M f := by
  have hU := read_letter h hp hw ha
  rw [he] at hU
  obtain ⟨b,hb,_⟩ := cut_word hU
  obtain ⟨c,hc,hc'⟩ := cut_word hb
  rw [ending hb,ending hc,endpoint hp hw.positive hc',jump_eq hp hv]
  have hj := transport_jump h hp y (undo M f)
  rw [← (h.width_iff.mp hw).2,cancel h] at hj
  rw [hj]

end Flint
end Harbor
end RankBand
end PMix.Fixed
