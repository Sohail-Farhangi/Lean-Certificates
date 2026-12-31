module

public import PCoeff.AbsoluteDirections
public import PCoeff.AbsolutePivot

/-! # Generating the reduced test directions from the full set of letters -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)

open PMix.Wedge

open PMix.Fixed.Order
variable {a b : Fin k} {L R : List (Fin k)}


theorem dir_stable (h : Axis p a b L R) {U : Submodule ℝ (Blade B.dim)}
    (ha : ∀ i, Along B.symp U (B.dir i)) : Stable B.symp U := by
  have hs := B.skew_symp h.1
  rintro u (⟨i,rfl⟩|⟨i,j,hij,rfl⟩)
  · rw [← B.dir_idx i]
    exact ha _ 1
  rw [← B.dir_idx i,← B.dir_idx j]
  have hl (t : Fin k) (ht : t ≠ a) :
      pair B.symp (B.dir a) (B.dir t) = 1 := by
    rw [B.dir_pair h.1,h.left_form ht]
  have hne := B.idx_inj.ne hij
  by_cases hi : B.idx i = a
  · rw [hi]
    rw [hi] at hne
    exact (ha _).plus hs (ha _) ((hl _ hne.symm).trans_ne one_ne_zero) 1
  by_cases hj : B.idx j = a
  · rw [hj,add_comm]
    exact (ha _).plus hs (ha _) ((hl _ hi).trans_ne one_ne_zero) 1
  exact pivot_sum hs (ha _) (ha _) (ha _) (hl _ hi) (hl _ hj) 1

end Frame

end Absolute

end PMix.Fixed
