module

public import PCoeff.EdgeStrict
public import PCoeff.EdgeLinear
public import PCoeff.EdgeEscape
public import PCoeff.PeakCut
public import PCoeff.DetectorUpper

/-! # A short-at-exit marked comparison on the return section -/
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

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}

open PMix.Fixed.Order
variable {g : Gaps r A J} {H : Block r A J 1} {i j : Fin k}


def Short (c : Block r A J 1) (f : Space k) :=
  ∀ y ∈ source r A, ∀ i, height r y ⬝ᵥ f < height r (undo (spell c) y) i

def Wins (c : Block r A J 1) (u : ℝ) (x y f : Space k) :=
  Short c f ∧ Above r (widthMap c x) y f (1-u)

def test (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) : Detector r A J :=
  fun u g x y ↦ ∃ f, Wins (fun _ ↦ g) u x y f

theorem mem_test :
    test r A J u (H 0) x y ↔ ∃ f, Wins H u x y f := by
  have h : (fun _ ↦ H 0) = H := funext fun i ↦ by rw [Subsingleton.elim i 0]
  unfold test
  rw [h]

include C

theorem fee_pos : 0 < (Speed.length A)⁻¹ := by
  have : NeZero k := C.ne
  exact inv_pos.mpr (Speed.length_pos A)

include hs in
theorem area_normal (hx : x ∈ slice J) (hy : y ∈ source r A) :
    (Speed.length A)⁻¹ ≤ height r y ⬝ᵥ x ∧ height r y ⬝ᵥ x ≤ 1 := by
  have hp := source_base C hs hy
  have he (a : ℝ) : ∑ i, a * x i = a := by rw [← mul_sum,hx.2.2,mul_one]
  constructor
  · exact (he _).ge.trans (sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right
      (source_floor C hs hy i) (hx.2.1 i)))
  refine le_trans ?_ (he 1).le
  exact sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right
    ((height_le hp.1 i).trans_eq hp.2) (hx.2.1 i))

end Return

end PMix.Fixed
