module

public import PCoeff.TwinMean
public import PCoeff.TicketCompare

/-! # All polynomial moments of the roof under the section law -/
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


theorem roof_nn (C : Return.Cut r A J) (w : Block r A J 1) : 0 ≤ roof 1 w :=
  le_trans (by have := C.log_pos; positivity) (C.linear w)

theorem ticket_moment (C : Return.Cut r A J) (hs : Standard r) (n : ℕ) :
    Summable (fun w : Block r A J 1 ↦ roof 1 w ^ n * ticket w) := by
  obtain ⟨σ,M⟩ := C.margins.exists
  obtain ⟨_,B,_,hB,H⟩ := ticket_compare C M hs
  have hσ : 0 < σ := by linarith [M.lt]
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  refine Summable.of_nonneg_of_le
    (fun w ↦ mul_nonneg (pow_nonneg (roof_nn C w) _) measureReal_nonneg) ?_
    (M.sum.mul_left (B * (n.factorial:ℝ) / σ ^ n))
  intro w
  have hr := roof_nn C w
  have hh := Real.pow_div_factorial_le_exp (σ * roof 1 w) (by positivity) n
  rw [mul_pow,div_le_iff₀ hf,mul_comm (σ ^ n)] at hh
  have ht := (H 1 w).2
  change ticket w ≤ B * Real.exp (-(k:ℝ) * roof 1 w) at ht
  refine (mul_le_mul_of_nonneg_left ht (pow_nonneg hr n)).trans ?_
  rw [show -(↑k-σ) * roof 1 w = σ * roof 1 w + -(k:ℝ) * roof 1 w by ring, Real.exp_add]
  field_simp
  rw [mul_comm (roof 1 w) σ,mul_comm (n.factorial:ℝ)]
  exact hh

end Dock
end PMix.Fixed
