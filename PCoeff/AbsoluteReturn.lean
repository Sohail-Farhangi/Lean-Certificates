module

public import PCoeff.AbsoluteSeparation
public import PCoeff.PositiveCut

/-! # The reduced first-return alphabet -/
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

open PMix.Fixed.Return PMix.Marker
variable {A J : List (Arrow (Fin k))} (C : Cut p A J)


def mat (i : Gaps p A J) := B.down (returnMatrix i)

theorem invert (hp : p.Valid) (hl : Walk p l p) : IsUnit (B.down (product ℝ l)) :=
  B.down_unit (descends_walk hp hl) (hl.product_isUnit ℝ)

include C

theorem mat_unit (hp : p.Valid) (i : Gaps p A J) : IsUnit (B.mat i) :=
  B.invert hp (segment_walk C.left C.right i.property.1)

theorem reduced (hp : p.Valid) (w : List (Gaps p A J)) :
    multiply B.mat w = B.down (product ℝ (Rauzy.expand w)) := by
  induction w with
  | nil => exact B.down_one.symm
  | cons i w ih =>
    change B.down (returnMatrix i) * multiply B.mat w =
      B.down (product ℝ (Rauzy.segment A J i.val ++ Rauzy.expand w))
    rw [ih,product_append,B.down_mul (descends_walk hp (segment_walk C.left C.right i.property.1))]
    rfl

theorem mark_len : 0 < (A++J).length := by
  have hk := C.rank
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have hn : i ≠ j := by simp [i,j]
  have hh := C.lp i j
  cases A
  · simp [product,hn] at hh
  simp

end Frame

end Absolute

end PMix.Fixed
