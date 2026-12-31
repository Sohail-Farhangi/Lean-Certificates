module

public import PCoeff.MoorTightness

/-! # The normalized height factor and its lower bounds -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

namespace Tight
variable (h : Tight p i j A R u x z)
include h


theorem positive (m) : 0 < factorAt p i j x z m := by
  unfold factorAt
  split
  · dsimp only
    split
    · exact div_pos (mul_pos (h.tall m) (h.width i)) h.area
    exact zero_lt_one.trans_le (le_max_left ..)
  exact zero_lt_one

omit h in
theorem above_one (hm : ¬ InteriorAt p i j m) : 1 ≤ factorAt p i j x z m := by
  unfold factorAt
  split
  · dsimp only; exact le_max_left ..
  exact le_rfl

theorem cover (hm : m ∈ outer i j) :
    height p z m * x i ≤ factorAt p i j x z m * (height p z ⬝ᵥ x) := by
  rw [← div_le_iff₀ h.area,factorAt,ite_eq_left hm]
  dsimp only
  split
  · exact le_rfl
  exact le_max_right ..

end Tight

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
