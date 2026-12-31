module

public import PCoeff.PlumeMeas
public import PCoeff.MeshDCT

/-! # Dominated convergence on each disjoint profile -/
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

variable {P : Plan k}

def chunk (W : Set (Joint k)) (n : ℕ) := W ∩ disjointed (bins k) n

theorem chunk_meas {W : Set (Joint k)} (hw : MeasurableSet W) (n : ℕ) :
    MeasurableSet (chunk W n) :=
  hw.inter (MeasurableSet.disjointed (bins_meas k) n)

theorem chunk_limit [F₀.IsCountablyGenerated] (Y : α → Set (Joint k)) (W : Set (Joint k))
    (hm : ∀ r, MeasurableSet (Y r))
    (he : ∀ᵐ y ∂volume, ∀ᶠ r in F₀, y ∈ Y r ↔ y ∈ W) (n : ℕ) :
    Tendsto (fun r ↦ volume.real (chunk (Y r) n)) F₀ (𝓝 (areaOf (chunk W n))) := by
  have hb (r) : chunk (Y r) n ⊆ bins k n := fun _ h ↦ disjointed_subset _ _ h.2
  have hl : ∀ᵐ y ∂volume, ∀ᶠ r in F₀, y ∈ chunk (Y r) n ↔ y ∈ chunk W n :=
    he.mono fun _ h ↦ h.mono fun _ hv ↦ and_congr_left' hv
  have hh : Integrable ((bins k n).indicator (fun _ ↦ (1:ℝ))) volume :=
    (integrable_indicator_iff (bins_meas k n)).mpr (integrableOn_const (bins_finite k n).ne)
  have hf := tendsto_integral_filter_of_dominated_convergence
    (l:=F₀) (μ:=volume) (F:=fun t ↦ (chunk (Y t) n).indicator (fun _ ↦ (1:ℝ)))
    (f:=(chunk W n).indicator (fun _ ↦ (1:ℝ))) _
    (Eventually.of_forall fun t ↦ (measurable_const.indicator (chunk_meas (hm t) n)).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun y ↦ by
      by_cases h : y ∈ chunk (Y t) n
      · simp [h,hb t h]
      by_cases g : y ∈ bins k n <;> simp [h,g])
    hh (hl.mono fun _ hy ↦ tendsto_const_nhds.congr'
      (hy.mono fun t ht ↦ by simp only [Set.indicator,ht]))
  exact hf.congr fun t ↦ integral_indicator_one (chunk_meas (hm t) n)


end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
