module

public import PCoeff.HelmPatch

/-! # The probability of any irregular visit is negligible on the logarithmic scale -/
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


def dimVisits (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (δ u : ℝ) :=
  ⋃ h : Site p, patch h E J δ u

theorem dim_limit (K : Return.Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hf : Solitary p) (hδ : 0 < δ) :
    Tendsto (fun u ↦ (pairedLaw p E J).real (dimVisits p E J δ u) / scale k u)
      (𝓝[>] 0) (𝓝 0) := by
  have := law_one K hs
  let _ := Fintype.ofFinite (Site p)
  have hh := tendsto_finsetSum Finset.univ (fun h (_ : h ∈ (Finset.univ : Finset (Site p))) ↦
    (billow_limit h hs hk hf hδ).div_const (normalizer p E J).toReal)
  simp only [zero_div,Finset.sum_const_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [unit_small] with u hu using div_nonneg measureReal_nonneg (scale_pos k hu).le
  filter_upwards [unit_small] with u hu
  unfold dimVisits
  refine (div_le_div_of_nonneg_right (measureReal_iUnion_fintype_le _) (scale_pos k hu).le).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  rw [div_right_comm _ (scale k u) (normalizer p E J).toReal]
  exact div_le_div_of_nonneg_right (patch_bound h K hs hc hk hf hu) (scale_pos k hu).le

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
