module

public import PCoeff.FogTiles

/-! # A single unconstrained coordinate costs one power of the scale -/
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


open Metric
variable {T D R : ℝ}

def coverTube (f : PanelLocal k →L[ℝ] (Fin k → ℝ)) (T d : ℝ) :=
  ⋃ m ∈ Finset.range (⌊2*T/d⌋₊+1), closedBall (f (gridPoint T d m)) (‖f‖*d)

theorem tube_vol (f : PanelLocal k →L[ℝ] (Fin k → ℝ)) (hd : 0 < d) (ht : 0 ≤ T) :
    volume (coverTube f T d) ≤ ENNReal.ofReal ((2*T/d+1)*(2*(‖f‖*d))^k) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp only [Real.volume_pi_closedBall _ (mul_nonneg (norm_nonneg f) hd.le),
    Fintype.card_fin,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (add_le_add
    (Nat.floor_le (div_nonneg (by positivity) hd.le)) le_rfl) (by positivity)

theorem tube_mem (f : PanelLocal k →L[ℝ] (Fin k → ℝ)) {Z : PanelLocal k}
    (ht : |Z.1| ≤ T) (hu : ‖Z.2‖ ≤ d) (hd : 0 < d) : f Z ∈ coverTube f T d := by
  obtain ⟨m,hm,hn⟩ := grid_near Z ht hu hd
  refine mem_iUnion₂.mpr ⟨m,hm,mem_closedBall.mpr ?_⟩
  rw [dist_eq_norm,← map_sub]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

end Strand

end Hinge

end Prism
end PMix.Fixed
