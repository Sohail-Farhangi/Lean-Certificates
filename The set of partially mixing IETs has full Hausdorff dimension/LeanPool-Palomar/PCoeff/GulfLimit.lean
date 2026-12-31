module

public import PCoeff.GulfFaint
public import PCoeff.GulfUnique

/-! # Negligible total mass of the visits missed by separation -/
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

theorem strays_limit (K : Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hf : Solitary p) (hρ : 0 < ρ) (hM : Exponential p E J ρ)
    (hp : 0 < δ) (hδ : Real.exp 1 * δ ≤ (Speed.length E)⁻¹) :
    Tendsto (massRatio p E J (strays p E J δ (Site.factor k ρ))) (𝓝[>] 0) (𝓝 0) := by
  have := law_one K hs
  let _ := Fintype.ofFinite (Site p)
  have hh := tendsto_finsetSum Finset.univ (fun h (_ : h ∈ (Finset.univ : Finset (Site p))) ↦
    stray_limit h K hs hc hk hf hρ hM hp hδ)
  simp only [Finset.sum_const_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [unit_small] with u hu using div_nonneg measureReal_nonneg (scale_pos k hu).le
  filter_upwards [unit_small] with u hu
  unfold massRatio strays
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (measureReal_iUnion_fintype_le _) (scale_pos k hu).le

end Gulf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
