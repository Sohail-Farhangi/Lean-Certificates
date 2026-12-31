module

public import PCoeff.DockDetect

/-! # Exponential tail control for the roof-weighted section law -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}


variable {w : Fin k} {R δ : ℝ} {D E : Port r A J p}


open Real

theorem exp_moment (C : Return.Cut r A J) (hs : Standard r) :
    ∃ σ : ℝ, 0 < σ ∧ Summable (fun w : Block r A J 1 ↦
      exp (σ * roof 1 w) * (roof 1 w * ticket w)) := by
  obtain ⟨a,M⟩ := C.margins.exists
  obtain ⟨_,B,_,hB,H⟩ := ticket_compare C M hs
  have ha : 0 < a := by linarith [M.lt]
  refine ⟨a/2,half_pos ha,Summable.of_nonneg_of_le
    (fun w ↦ mul_nonneg (exp_pos _).le (mul_nonneg (roof_nn C w) measureReal_nonneg)) ?_
    (M.sum.mul_left (B / (a/2)))⟩
  intro w
  have hr := roof_nn C w
  have ht := (H 1 w).2
  change ticket w ≤ B * exp (-(k:ℝ) * roof 1 w) at ht
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hr)
    (exp_pos _).le).trans ?_
  rw [show -(↑k-a) * roof 1 w = a/2 * roof 1 w +
      (a/2 * roof 1 w + -(k:ℝ) * roof 1 w) by ring,exp_add,exp_add]
  have he := Real.add_one_le_exp (a/2 * roof 1 w)
  field_simp
  rw [div_mul_eq_mul_div] at he
  linarith only [he]

end Dock
end PMix.Fixed
