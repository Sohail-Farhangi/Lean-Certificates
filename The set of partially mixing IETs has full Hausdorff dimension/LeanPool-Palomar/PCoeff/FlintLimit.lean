module

public import PCoeff.FlintTall
public import PCoeff.FlintSign

/-! # An indefinite dual vector limits all excess tower heights -/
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


def Signed (p : Rows (Fin k)) (f : Fin k → ℝ) :=
  (∀ j, 0 ≤ height p f j) ∨ (∀ j, height p f j ≤ 0)

theorem signed (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hx : Normalized x) (hz : ∀ j, 0 < height p z j) (hc : ∀ j, height p z j ≤ 1)
    (ht : 0 ≤ height p z ⬝ᵥ f)
    (hl : missed p x f < (height q (undo M z) i - height p z ⬝ᵥ f) * y i) :
    Signed q (undo M f) := by
  have hv := tall h hp hw hx hz hc ht hl
  have hn (j : Fin k) : 0 ≤ (Pi.single i 1 : Fin k → ℝ) j := by
    by_cases he : j = i <;> simp [he]
  rcases lt_trichotomy (p.jump x ⬝ᵥ f) 0 with hs|hs|hs
  · right
    intro j
    exact neg_nonneg.mp ((hn j).trans (hv.negative h hp hw hs j))
  · have he := transport_jump h hp y (undo M f)
    rw [← (h.width_iff.mp hw).2,cancel h,Arc.dual (h.valid hp),hs] at he
    have hh := hv.gap h hp y (h.width_iff.mp hw).1
    rw [← he,abs_zero] at hh
    exact (((h.width_iff.mp hw).1 i).not_ge hh).elim
  exact .inl fun j ↦ (hn j).trans (hv.positive h hp hw hs j)

end Flint
end Harbor
end RankBand
end PMix.Fixed
