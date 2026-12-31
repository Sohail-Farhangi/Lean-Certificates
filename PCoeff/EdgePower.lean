module

public import PCoeff.EdgeParts

/-! # Evaluation of the interior score, including the empty class -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}

variable {s : ℝ} {L : List (Fin k)}

open PMix.Fixed.Clock.Score
variable {D : Finset (List (Fin k))}


theorem size_eq_lengths (hp : Standard p) (hx : ∀ i, 0 < x i)
    (he : ∀ w, w ∈ D ↔ w ∈ eligible p v) :
    size (parts p D x) = Score.lengths p D x := by
  rcases D.eq_empty_or_nonempty with rfl|h
  · funext i
    simp [size,parts,Score.lengths]
  exact union_size hp hx (fits_class he h)

theorem eq_power (hp : Standard p) (hx : ∀ i, 0 < x i) (hs : s = p.jump x ⬝ᵥ v)
    (he : ∀ w, w ∈ D ↔ w ∈ eligible p v) (z : Fin k → ℝ) :
    internal p x z v s = power p D x (height p z) := by
  rw [power,← size_eq_lengths hp hx he]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [share,eq_parts hp.1 hx hs he,measureReal_def,measure_preimage_add_right]
  rfl

theorem nonempty_of_power (h : 0 < power p D x z) : D.Nonempty := by
  by_contra! he
  simp [he,power,Score.lengths,dotProduct] at h

end Edge

end PMix.Fixed
