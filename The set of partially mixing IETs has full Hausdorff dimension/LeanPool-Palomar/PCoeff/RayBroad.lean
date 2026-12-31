module

public import PCoeff.RayLimits

/-! # Union bound for the broad fan event -/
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

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Anchor
variable (h : Anchor p)

open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))} {D : Port p E J h.chart.val}


def broad (E J : List (Arrow (Fin k))) (u : ℝ) :=
  ⋃ D : Port p E J h.chart.val, D.event (h.upper u)

theorem broad_meas (K : Return.Cut p E J) (u : ℝ) :
    MeasurableSet (h.broad E J u) :=
  MeasurableSet.iUnion fun D ↦ D.event_meas K (h.event_upper _)

def upperVol (u : ℝ) :=
  volume (Dock.region h.chart.val (h.upper u) (readWidth h.w))

def lowerVol (δ Q u : ℝ) :=
  volume (Dock.region h.chart.val (h.lower δ Q u) (readWidth h.w))

theorem upperVol_ne (hs : Standard p) (hk : 3 ≤ k) (hu : u ∈ Ioo (0:ℝ) 1) :
    h.upperVol u ≠ ∞ := by
  rw [upperVol,upper,rotated_region _ _ _ (flash_event ..)]
  exact globe_finite h.fan hk (h.available hs) hu

theorem lowerVol_le (δ Q u : ℝ) : h.lowerVol δ Q u ≤ h.upperVol u :=
  measure_mono fun _ ha ↦ ⟨ha.1,⟨h.lower_sub _ _ _ ha.2.1.1,ha.2.1.2⟩,ha.2.2⟩

theorem broad_le (K : Return.Cut p E J) (hs : Standard p) (hc : Clean (E++J)) (u : ℝ) :
    normalizer p E J * pairedLaw p E J (h.broad E J u) ≤ h.upperVol u := by
  rw [upperVol,kac K hs hc h.chart.property (h.event_upper u) (read_gauge ..)]
  exact mul_le_mul_of_nonneg_left (measure_iUnion_le _) bot_le

end Anchor

end Strand

end Hinge

end Prism
end PMix.Fixed
