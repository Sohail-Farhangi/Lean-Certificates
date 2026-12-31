module

public import PCoeff.ClockOpen
public import PCoeff.ClockTubes

/-! # Large returns at a single time for the absolute clock -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}


theorem Absolute.hit (h : Absolute p) (hp : p.Valid)
    (g : Walk p l r) (hw : Widths l y x) (hy : Normalized y) (ht : ∀ i, x i ≤ t)
    (m : ℕ) (hm : ∀ i, m ≤ (itinerary l i).length)
    (hn : w ≠ []) {D : Finset (List (Fin k))} {E : Fin k → Set ℝ} (he : Covers r x D w E) :
    ∃ n ≥ m, tick l ⬝ᵥ size E ≤ μ.real (nearSet (p.iet y) n t) := by
  refine ⟨time l w,time_lower hm hn,?_⟩
  have ha : ∀ u ∈ D, same r u w → ∃ j ∈ range 1, time l u = time l w + j :=
    fun _ _ hh ↦ ⟨0,by simp,h.exact_time g hp hh⟩
  simpa [Shift.tube] using he.mass_le g hp hw hy ht ha

end Clock

end PMix.Fixed
