module

public import PCoeff.GleamSpark
public import PCoeff.GleamFinite

/-! # The first-order coefficient for isolated fan visits -/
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


variable {Q : ℝ}

theorem flare_globe (p : Rows (Fin k)) (i j w : Fin k) (δ Q u : ℝ) :
    flare p i j w δ Q u ⊆ globe p i j w u :=
  fun _ h ↦ lamp_le _ _ _ _ _ _ (flare_le _ _ _ _ _ _ _ h).1

theorem flare_limit (L : Fan p i j w) (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hδ : 0 < δ) (hQ : 0 < Q) :
    Tendsto (fun u ↦ volume.real (flare p i j w δ Q u) / scale k u) (𝓝[>] 0)
      (𝓝 (leading p i j w)) := by
  have hl := ((torch_limit L hk ho hδ).sub (tiny_negligible L hk ho)).sub
    (Hazard.alarm_negligible L hk ho hQ)
  rw [sub_zero,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (globe_limit L hk ho) ?_ ?_
  · filter_upwards [unit_small] with u hu
    have hg := globe_finite L hk ho hu
    have hs := flare_globe p i j w δ Q u
    have he := measure_ne_top_of_subset
      (show flare p i j w δ Q u ∪ tiny p i j w u ∪ Hazard.alarmed p i j w Q u ⊆
        globe p i j w u from union_subset (union_subset hs (fun _ h ↦ h.1)) inter_subset_left) hg
    have hh := (measureReal_mono (torch_le p i j w δ Q u) he).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
    rw [← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [hh]) (scale_pos k hu).le
  filter_upwards [unit_small] with u hu
  exact div_le_div_of_nonneg_right
    (measureReal_mono (flare_globe ..) (globe_finite L hk ho hu)) (scale_pos k hu).le

end Strand

end Hinge

end Prism
end PMix.Fixed
