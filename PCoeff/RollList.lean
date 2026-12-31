module

public import PCoeff.RollPos
public import PCoeff.ReverseSpeed

/-! # A common rate for all prefixes, on the normalized row side -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open PMix.Fixed.Clock
variable {d : ℝ}


def shrink (J : List (Arrow (Fin k))) := 1-(Speed.length J)⁻¹

include C

theorem shrink_mem : shrink J ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨h,h'⟩ := C.pos_inv J
  rw [shrink,Set.mem_Ioo]
  constructor <;> linarith

theorem roll_one (hx : x ∈ simplex k) (hy : y ∈ simplex k)
    (h : Close x y d) (hd : 0 ≤ d) (i : Gaps r A J) :
    Close (roll (Rauzy.segment A J i.val) x) (roll (Rauzy.segment A J i.val) y)
      (shrink J*d) := by
  have : NeZero k := C.ne
  rw [Rauzy.segment,List.append_assoc,roll_append C.right hx,roll_append C.right hy]
  exact roll_noninc _ (roll_mem J hx) (roll_mem J hy) (roll_pos C.rp hx hy h hd)
    (mul_nonneg (shrink_mem C).1.le hd)

theorem roll_list (hx : x ∈ simplex k) (hy : y ∈ simplex k)
    (h : Close x y d) (hd : 0 ≤ d) (w : List (Gaps r A J)) :
    Close (roll (Rauzy.expand w) x) (roll (Rauzy.expand w) y)
      (shrink J ^ w.length * d) := by
  induction w generalizing x y d with
  | nil => simpa only [Rauzy.expand,List.flatMap_nil,roll_nil hx,roll_nil hy,
      List.length_nil,pow_zero,one_mul] using h
  | cons i w ih =>
    have he : Rauzy.expand (i::w) = Rauzy.segment A J i.val ++ Rauzy.expand w := rfl
    have hi := segment_walk C.left C.right i.property.1
    rw [he,roll_append hi hx,roll_append hi hy,List.length_cons,pow_succ,mul_assoc]
    exact ih (roll_mem _ hx) (roll_mem _ hy) (roll_one C hx hy h hd i)
      (mul_nonneg (shrink_mem C).1.le hd)

end Return

end PMix.Fixed
