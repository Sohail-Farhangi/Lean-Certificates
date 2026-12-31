module

public import PCoeff.PlumeAsymptotic

/-! # An index chosen at a prescribed proportion of logarithmic time -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}


def pick (η u : ℝ) := ⌊η * ((steps u : ℝ)+1)⌋₊

def width (η u : ℝ) := point u (pick η u)

def tilt (K η u : ℝ) := K * u / width η u

theorem width_pos (η : ℝ) (hu : 0 < u) : 0 < width η u :=
  mul_pos hu (by positivity)

theorem tilt_pos (η : ℝ) (hk : 0 < K) (hu : 0 < u) : 0 < tilt K η u :=
  div_pos (mul_pos hk hu) (width_pos η hu)

theorem pick_bounds (hη : 0 ≤ η) (u : ℝ) :
    η*(steps u:ℝ) - 1 ≤ (pick η u : ℝ) ∧
      (pick η u : ℝ) ≤ η*(steps u:ℝ) + η := by
  have hh : 0 ≤ η*((steps u:ℝ)+1) := by positivity
  unfold pick
  constructor
  · linarith only [Nat.lt_floor_add_one (η*((steps u:ℝ)+1)),hη]
  linarith only [Nat.floor_le hh]

theorem pick_limit (hη : 0 ≤ η) :
    Tendsto (fun u ↦ (pick η u:ℝ) / size u) (𝓝[>] 0) (𝓝 (η*(1/log 2))) := by
  have hi := tendsto_const_nhds (x:=η) |>.mul steps_limit
  have hs (c : ℝ) : Tendsto (fun u ↦ c / size u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop size_top
  have hl := hi.sub (hs 1)
  have hu := hi.add (hs η)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [unit_small] with u hh
    rw [← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right (pick_bounds hη u).1 (steps_pos hh).le
  filter_upwards [unit_small] with u hh
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (pick_bounds hη u).2 (steps_pos hh).le

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
