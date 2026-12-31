module

public import PCoeff.FlintLock

/-! # Two-sided rigidity in a single cut, without faithfulness -/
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


theorem paired (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hx : Normalized x) (hz : ∀ j, 0 < height p z j) (hc : ∀ j, height p z j ≤ 1)
    (hh : 0 ≤ height q (undo M z) i) (ht : 0 ≤ height p z ⬝ᵥ f)
    (hl : missed p x f < height q (undo M z) i * (y i - |p.jump x ⬝ᵥ f|))
    (hr : missed p x f < (height q (undo M z) j - height p z ⬝ᵥ f) * y j) :
    multiple q (undo M f) i := by
  have hs := signed h hp hw hx hz hc ht hr
  rw [missed_eq hp hx.1 rfl] at hl
  exact lock h hp hw hx hc hh hl hs

end Flint
end Harbor
end RankBand
end PMix.Fixed
