module

public import PCoeff.HarborAbsolute
public import PCoeff.HarborMissed

/-! # The unweighted error for an ordinary power -/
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

def errorSet (p : Rows (Fin k)) (x : Fin k → ℝ) (n : ℕ) (s : ℝ) :=
  {a | a ∈ base x ∧ (p.iet x)^[n] a ≠ a+s}

theorem error_le (ht : Absolute p) (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hs : s = p.jump x ⬝ᵥ f) (hn : (n:ℝ) = ∑ i, f i) :
    volume.real (errorSet p x n s) ≤ missed p x f := by
  apply measureReal_mono _ (measure_ne_top_of_subset Set.sdiff_subset (finite_base x))
  rintro a ⟨ha,h⟩
  refine ⟨ha,fun he ↦ h ?_⟩
  have hh := common_step ht hn ((works_iff hp hx hs).mp he)
  simpa only [first,add_sub_cancel_right] using hh

end Harbor
end RankBand
end PMix.Fixed
