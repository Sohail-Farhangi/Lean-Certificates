module

public import PCoeff.PlumeHorizontal
public import PCoeff.PlumeVertical

/-! # The critical volume factor does not depend on the block size -/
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

namespace Plan
variable (P : Plan k)

theorem chart_det (ha : 0 < a) (ht : 0 < t) :
    |LinearMap.det (P.chart a t)| = 2*(a*t)^(k-1) := by
  rw [chart,LinearMap.det_prodMap,P.expand_det,lift,LinearMap.det_comp,P.rise_det,
    abs_mul,abs_mul (LinearMap.det (reflect P.pivot (gather P.rare))),reflect_det P.gather_one,one_mul,abs_of_pos (by positivity),
    abs_of_pos (by positivity),mul_assoc (2*a^(k-1)),← pow_add,P.size,mul_pow,mul_assoc]

theorem chart_volume (ha : 0 < a) (ht : 0 < t)
    (E : Set (Joint k)) :
    volume (P.chart a t '' E) = ENNReal.ofReal (2*(a*t)^(k-1)) * volume E := by
  have : MeasurableAdd (Fin k → ℝ) := ⟨fun x ↦ by fun_prop, fun x ↦ by fun_prop⟩
  have : (volume : Measure ((Fin k → ℝ) × (Fin k → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  rw [Measure.addHaar_image_linearMap,P.chart_det ha ht]

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
