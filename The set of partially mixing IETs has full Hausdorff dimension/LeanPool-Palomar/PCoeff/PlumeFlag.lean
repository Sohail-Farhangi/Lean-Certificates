module

public import PCoeff.PlumePanel

/-! # Weighted test against an expanding width -/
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

namespace Plume
open Cavity
variable {D : ProbeSpace k}

variable {f g : Fin k → ℕ} {N₀ : ℕ}

theorem flag_cap (ha : Band s N₀) (ht : 0 < t) (hv : |s| * |a| ≤ t) (hh : 0 < N₀) :
    |a| ≤ t * (8*(2:ℝ)^0 / 2^N₀) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm |a|]
  exact (mul_le_mul_of_nonneg_right (ha.low hh) (abs_nonneg _)).trans
    (hv.trans (le_mul_of_one_le_right ht.le (by norm_num)))

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
