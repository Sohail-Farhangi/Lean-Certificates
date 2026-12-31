module

public import PCoeff.GulfStray

/-! # A negligible set of visits that have not been separated -/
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
namespace Gulf
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper


variable {ρ : ℝ}

theorem stray_limit (h : Site p) (K : Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hf : Solitary p) (hρ : 0 < ρ) (hM : Exponential p E J ρ)
    (hp : 0 < δ) (hδ : Real.exp 1 * δ ≤ (Speed.length E)⁻¹) :
    Tendsto (fun u ↦ (pairedLaw p E J).real (stray h E J δ (Site.factor k ρ) u) / scale k u)
      (𝓝[>] 0) (𝓝 0) := by
  have := law_one K hs
  have ht := ((h.cost_limit hs hk hf).div_const (normalizer p E J).toReal).sub
    (h.limit_pool K hs hc hk hf (h.full_signal hs hk hf) hρ hM hp hδ)
  rw [sub_self] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [unit_small] with u hu using div_nonneg measureReal_nonneg (scale_pos k hu).le
  filter_upwards [unit_small] with u hu
  rw [div_right_comm _ (scale k u) (normalizer p E J).toReal,← sub_div]
  refine div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr ?_) (scale_pos k hu).le
  have hn := ENNReal.toReal_pos_iff.mpr (norm_good K hs)
  have he := ENNReal.toReal_mono ((h.limit hk hs hf).finite u hu)
    (stray_sum h K hs hc hk hu δ (Site.factor k ρ))
  rw [ENNReal.toReal_mul,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),mul_comm] at he
  exact (le_div_iff₀ hn).mpr he

end Gulf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
