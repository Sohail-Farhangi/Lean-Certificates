module

public import PCoeff.RayWindow
public import PCoeff.FlagInterior

/-! # The two limits per anchor coincide -/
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


def coeff := leading (face h.side h.chart.val) h.i h.j h.w

theorem available (hs : Standard p) :
    (interior (cone (face h.side h.chart.val))).Nonempty := by
  obtain ⟨l,hl⟩ := h.chart.property
  obtain ⟨z,hz⟩ := hs.interior_point
  exact ⟨_,face_inside _ (undo_inside hl hs.1 hz)⟩

theorem upper_limit (hs : Standard p) (hk : 3 ≤ k) :
    Tendsto (fun u ↦ volume.real (Dock.region h.chart.val (h.upper u) (readWidth h.w)) /
      scale k u) (𝓝[>] 0) (𝓝 h.coeff) := by
  simp only [Measure.real,upper,rotated_region _ _ _ (flash_event ..)]
  exact globe_limit h.fan hk (h.available hs)

theorem lower_limit (hs : Standard p) (hk : 3 ≤ k) (hδ : 0 < δ) (hQ : 0 < Q) :
    Tendsto (fun u ↦ volume.real (Dock.region h.chart.val (h.lower δ Q u) (readWidth h.w)) /
      scale k u) (𝓝[>] 0) (𝓝 h.coeff) := by
  simp only [Measure.real,lower,rotated_region _ _ _ (spark_event ..)]
  exact flare_limit h.fan hk (h.available hs) hδ hQ

end Anchor

end Strand

end Hinge

end Prism
end PMix.Fixed
