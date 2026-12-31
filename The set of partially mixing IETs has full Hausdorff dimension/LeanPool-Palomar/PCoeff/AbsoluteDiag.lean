module

public import PCoeff.AbsoluteTest
public import PCoeff.AbsoluteDirections
public import PCoeff.AbsoluteInterior

/-! # Detecting two independent quotient directions at a non-flat order -/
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


def diag (a b : Fin k) := B.dir a + B.dir b

theorem diag_pair (h : Axis p a b L R) (hi : i ∈ L) :
    pair B.symp (B.diag a b) (B.dir i) = 0 := by
  rw [diag,pair,add_vecMul,add_dotProduct]
  change pair B.symp (B.dir a) (B.dir i) + pair B.symp (B.dir b) (B.dir i) = 0
  rw [B.dir_pair h.1,B.dir_pair h.1,h.left_form (h.mid hi).1,h.right_form (h.mid hi).2,
    add_neg_cancel]

theorem slope_ne (h : Axis p a b L R) (hj : j ∈ L) (hne : form p i j ≠ 0) :
    let N := slope B.symp (B.dir i) (B.diag a b)
    cross (N *ᵥ B.dir j) (N *ᵥ B.dir a) ≠ 0 := by
  apply slope_test _ (B.diag_pair h hj)
  · rw [diag,pair,add_vecMul,add_dotProduct]
    change pair B.symp (B.dir a) (B.dir a) + pair B.symp (B.dir b) (B.dir a) ≠ 0
    rw [pair_diag (B.skew_symp h.1),B.dir_pair h.1,h.right_form h.2.1]
    norm_num
  rwa [B.dir_pair h.1]

end Frame

end Absolute

end PMix.Fixed
