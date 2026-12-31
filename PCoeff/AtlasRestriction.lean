module

public import PCoeff.AbsoluteBundleGe
public import PCoeff.LineageRoute
public import PCoeff.AbsoluteBasic

/-! # The integral initial height and all later heights restrict exactly -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
variable (U : Atlas n)

open PMix.Fixed
variable (B : Fixed.Absolute.Frame U.ch.row)


def shrunk := U.initialHeight ᵥ* B.inc

theorem initial_ge (i) : 1 ≤ U.initialHeight i := by
  change 1 ≤ tick U.init.path i
  rw [tick_eq]
  exact_mod_cast (itinerary_pos U.init.path i)

theorem shrunk_ge (i) : 1 ≤ U.shrunk B i := by
  rw [shrunk,B.inc_row]
  exact U.initial_ge _

theorem primitive : Primitive (U.shrunk B) :=
  B.primitive_clock U.ch.standard.1 U.init.absolute U.init.valid U.init.walk

theorem path_down (w) :
    multiply (B.bundle U.label) w = B.down (product ℝ (U.path w)) := by
  induction w with
  | nil => exact B.down_one.symm
  | cons i w ih =>
    change B.down (product ℝ (U.pulse i)) * multiply (B.bundle U.label) w =
      B.down (product ℝ (U.pulse i ++ U.path w))
    rw [product_append,ih,pulse,B.down_mul
      (Fixed.Absolute.descends_walk U.ch.standard.1 (U.ch.cut.loop (U.label i).word))]

theorem restricted (ω : ℕ → Fin U.m) (b : ℕ) :
    height (B.bundle U.label) (U.shrunk B) ω b =
      height U.mat U.initialHeight ω b ᵥ* B.inc := by
  have he : (U.initialHeight ᵥ* B.inc) ᵥ* B.cut = U.initialHeight :=
    B.factor fun _ hz ↦ U.init.absolute.kills U.init.walk U.init.valid hz
  rw [height,height,shrunk,U.path_down B,U.path_matrix,Fixed.Absolute.Frame.down,
    ← vecMul_vecMul,← vecMul_vecMul,he]

end Atlas

end PMix.Lineage
