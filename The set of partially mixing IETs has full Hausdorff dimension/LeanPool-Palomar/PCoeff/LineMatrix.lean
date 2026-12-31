module

public import PCoeff.LineLoss
public import PCoeff.LinePairs

/-! # An integral bilinear piece for each measured deficit -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}


def sizeBound (p : Rows (Fin k)) (N : ℕ) :=
  k * (fee p * (1+rate p N) + fee p * (1+rate p N))

theorem loss_pair (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hn : ∀ w ∈ eligible p v, w.length ≤ N) (y : Fin k → ℝ) :
    Pair (sizeBound p N) x y (loss p v x y) := by
  rw [loss_eq,sizeBound,show k * (fee p * (1+rate p N) + fee p * (1+rate p N)) =
      (univ : Finset (Fin k)).card * (fee p * (1+rate p N) + fee p * (1+rate p N)) by simp]
  apply pair_sum
  intro i _
  exact (term hp hx hn (top_fee p) i (line_up p i) y).add
    (term hp hx hn (bot_fee p) i (line_dn p i) y)

end Pencil

end PMix.Fixed
