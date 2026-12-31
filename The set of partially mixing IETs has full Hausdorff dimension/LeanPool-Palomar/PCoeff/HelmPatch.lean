module

public import PCoeff.HelmDim

/-! # Negligible volume and first moment for the irregular terminal section -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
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

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Helm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}


variable (h : Site p)

theorem billow_limit (hs : Standard p) (hk : 3 ≤ k) (hf : Solitary p) (hδ : 0 < δ) :
    Tendsto (fun u ↦ volume.real (billow h δ u) / scale k u) (𝓝[>] 0) (𝓝 0) := by
  have ht := (h.cost_limit hs hk hf).sub (h.full_signal hs hk hf δ 1 hδ one_pos)
  rw [sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [unit_small] with u hu
  have hh : Dock.region h.chart.val (h.lower δ 1 u) (readWidth h.w) ⊆
      Axis.strip h.chart.val h.w h.zone u :=
    fun _ ha ↦ ⟨ha.1,⟨⟨h.lower_sub _ _ _ ha.2.1.1,ha.2.1.2⟩,ha.2.2⟩⟩
  rw [billow_eq,measureReal_sdiff hh
    (region_meas _ _ (h.event_lower ..)) ((h.limit hk hs hf).finite u hu),sub_div]
  rfl

def patch (E J : List (Arrow (Fin k))) (δ u : ℝ) :=
  ⋃ D : Port p E J h.chart.val, D.event (dimmer h δ u)

theorem patch_bound (K : Return.Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hf : Solitary p) (hu : u ∈ Ioo (0:ℝ) 1) :
    (pairedLaw p E J).real (patch h E J δ u) ≤
      volume.real (billow h δ u) / (normalizer p E J).toReal := by
  have hn := ENNReal.toReal_pos_iff.mpr (norm_good K hs)
  have h₀ : normalizer p E J * pairedLaw p E J (patch h E J δ u) ≤
      volume (billow h δ u) := by
    rw [billow,kac K hs hc h.chart.property (dim_event ..) (read_gauge ..)]
    exact mul_le_mul_of_nonneg_left (measure_iUnion_le _) bot_le
  have hh := measure_ne_top_of_subset (billow_le h δ u) ((h.limit hk hs hf).finite u hu)
  have he := ENNReal.toReal_mono hh h₀
  rw [ENNReal.toReal_mul,mul_comm] at he
  exact (le_div_iff₀ hn).mpr he

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
