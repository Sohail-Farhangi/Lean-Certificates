module

public import PCoeff.EdgeBefore
public import PCoeff.EdgeArea
public import PCoeff.ClockGuard

/-! # The normalized cost of the endpoints discarded at an earlier split -/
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


def Above (r : Rows (Fin k)) (x z f : Space k) (B : ℝ) : Prop :=
  (∀ i, |r.jump x ⬝ᵥ f| ≤ x i) ∧
  B * (height r z ⬝ᵥ x) ≤ Edge.value r x z f (r.jump x ⬝ᵥ f)

include C hs

theorem toll_estimate (w : Block r A J n) (hx : Normalized x) (hz : z ∈ source r A) :
    0 < height r z ⬝ᵥ (product ℝ (spell w) *ᵥ x) ∧
    1 ≤ toll A n * (height r z ⬝ᵥ (product ℝ (spell w) *ᵥ x)) := by
  have hk := C.large
  have hA : 0 < Speed.length A := letI := C.ne; Speed.length_pos A
  have hp : 0 < (k:ℝ)^n := pow_pos (by linarith) _
  have he := old_area C hs w hx hz
  refine ⟨(mul_pos (inv_pos.mpr hA) hp).trans_le he,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (div_pos hA hp).le)
  rw [toll,div_mul_eq_mul_div,mul_inv_cancel_left₀ hA.ne',div_self hp.ne']

end Return

end PMix.Fixed
