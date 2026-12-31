module

public import PCoeff.CavityHold
public import PCoeff.TrailBack

/-! # A scale-independent estimate for every fan band -/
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


def basin (p : Rows (Fin k)) (i j w : Fin k) (a u : ℝ) :=
  {y : (Fin k → ℝ) × (Fin k → ℝ) | Cavity.Shard p i j w a u y.1 y.2}

def bowl (p : Rows (Fin k)) := toMeasurable volume (⋃ i, Cavity.vault p i)

theorem bowl_meas (p : Rows (Fin k)) : MeasurableSet (bowl p) :=
  measurableSet_toMeasurable ..

theorem bowl_finite (hp : p.Valid) (ho : (interior (cone p)).Nonempty) :
    volume (bowl p) < ∞ := by
  rw [bowl,measure_toMeasurable]
  refine lt_of_le_of_lt (measure_iUnion_le _) ?_
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ Cavity.vault_finite hp ho i

theorem basin_bound (L : Fan p i j w) (hk : 2 ≤ k) (ha : 0 < a) (hu : 0 < u) :
    volume (basin p i j w a u) ≤ ENNReal.ofReal (2*u^(k-1)) * volume (bowl p) := by
  rw [inflate_back L hk ha hu]
  exact mul_le_mul_right (measure_mono ((Cavity.shard_pre L ha hu).trans
    ((subset_iUnion (Cavity.vault p) i).trans (subset_toMeasurable volume _)))) _

theorem basin_cost (L : Fan p i j w) (hk : 2 ≤ k) (ho : (interior (cone p)).Nonempty)
    (ha : 0 < a) (hu : 0 < u) :
    volume.real (basin p i j w a u) ≤ 2*u^(k-1)*volume.real (bowl p) := by
  have hf := bowl_finite L.valid ho
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne)
    (basin_bound L hk ha hu)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh

end Strand

end Hinge

end Prism
end PMix.Fixed
