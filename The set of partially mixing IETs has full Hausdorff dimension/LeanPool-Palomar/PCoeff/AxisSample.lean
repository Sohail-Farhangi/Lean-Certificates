module

public import PCoeff.AxisSlot

/-! # Equal-weight sampling of a finite family -/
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


def sample (u : ℝ) (g : ℕ → ℝ) (η : ℝ) :=
  ∑ m ∈ Finset.range (steps u+1), (slot (steps u) m).indicator (fun _ ↦ g m) η

theorem inside (h : η ∈ Ico (0:ℝ) 1) (u : ℝ) (g : ℕ → ℝ) :
    sample u g η = g (pick η u) := by
  rw [sample,Finset.sum_eq_single_of_mem (pick η u) (pick_range h u)]
  · exact indicator_of_mem ((slot_pick h u _).mpr rfl) _
  intro j _ hj
  exact indicator_of_notMem (mt (slot_pick h u _).mp (Ne.symm hj)) _

theorem outside (h : η ∉ Ico (0:ℝ) 1) (u : ℝ) (g : ℕ → ℝ) :
    sample u g η = 0 := by
  exact Finset.sum_eq_zero fun _ hm ↦ indicator_of_notMem (fun hh ↦ h (slot_sub hm hh)) _

theorem sample_meas (u : ℝ) (g : ℕ → ℝ) : Measurable (sample u g) :=
  Finset.measurable_fun_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ico

theorem area (u : ℝ) (g : ℕ → ℝ) :
    ∫ η, sample u g η ∂volume =
      (∑ m ∈ Finset.range (steps u+1), g m)/((steps u:ℝ)+1) := by
  have hm (m) : Integrable ((slot (steps u) m).indicator (fun _ ↦ g m)) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))
  unfold sample
  rw [integral_finsetSum _ (fun m _ ↦ hm m),Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_indicator (show MeasurableSet (slot _ m) from measurableSet_Ico),
    setIntegral_const,slot_vol,smul_eq_mul]
  ring

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
