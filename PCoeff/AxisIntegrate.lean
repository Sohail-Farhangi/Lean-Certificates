module

public import PCoeff.AxisSample
public import PCoeff.AxisGeneric

/-! # Integrating the slice limits -/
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


variable {g : ℝ → ℕ → ℝ} {h : ℝ → ℝ}

theorem integrate (hb : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ m, |g u m| ≤ K)
    (hl : ∀ η ∈ Ico (0:ℝ) 1, Clear η →
      Tendsto (fun u ↦ g u (pick η u)) (𝓝[>] 0) (𝓝 (h η))) :
    Tendsto (fun u ↦ (∑ m ∈ Finset.range (steps u+1), g u m)/((steps u:ℝ)+1))
      (𝓝[>] 0) (𝓝 (∫ η in Ico (0:ℝ) 1, h η)) := by
  let D := Ico (0:ℝ) 1
  have hi : Integrable (D.indicator (fun _ ↦ K)) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))
  have ht := tendsto_integral_filter_of_dominated_convergence (l:=𝓝[>] (0:ℝ)) (μ:=volume)
    (F:=fun u ↦ sample u (g u)) (f:=D.indicator h) (D.indicator (fun _ ↦ K))
    (Eventually.of_forall fun _ ↦ (sample_meas ..).aestronglyMeasurable)
    (hb.mono fun u hu ↦ Eventually.of_forall fun η ↦ by
      by_cases he : η ∈ D
      · rw [inside he,Real.norm_eq_abs,indicator_of_mem he]
        exact hu _
      rw [outside he,indicator_of_notMem he,norm_zero])
    hi (generic.mono fun η he ↦ by
      by_cases hx : η ∈ D
      · rw [indicator_of_mem hx]
        exact (hl η hx he).congr fun _ ↦ (inside hx ..).symm
      rw [indicator_of_notMem hx]
      exact tendsto_const_nhds.congr fun _ ↦ (outside hx ..).symm)
  rw [integral_indicator (show MeasurableSet D from measurableSet_Ico)] at ht
  exact ht.congr fun u ↦ area u (g u)

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
