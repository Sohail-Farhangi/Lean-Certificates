module

public import PCoeff.TorchWide
public import PCoeff.TorchFit

/-! # Common numerical thresholds for the wide-visit exclusion -/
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
namespace Torch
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

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}


def factor (k : ℕ) (u : ℝ) := Hinge.size u ^ Flare.power k

structure Range (T : Shining π) (D δ u : ℝ) : Prop where
  pos : 0 < u
  well : 1 ≤ Hinge.size (D*u)
  high : k ≤ Hinge.size (D*u)
  budget : Tight T (rate D/Hinge.size (D*u))
  small : wallRate T*u < T.eps
  heat : 16*((k:ℝ)+1)*(wallRate T*u) < (Speed.length T.L)⁻¹
  enough : 8 ≤ factor k (D*u)
  large : 4 ≤ factor k (D*u)*δ

theorem range (T : Shining π) (hD : 0 < D) (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), Range T D δ u := by
  have hi : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun u : ℝ ↦ wallRate T*u) (𝓝[>] 0) (𝓝 0) := by
    simpa using hi.const_mul (wallRate T)
  have hl := hh.const_mul (16*((k:ℝ)+1))
  rw [mul_zero] at hl
  have he := size_top.comp (dilate hD)
  filter_upwards [unit_small,he.eventually (eventually_ge_atTop 1),
    he.eventually (eventually_ge_atTop (k:ℝ)),tight_rate T hD,
    hh.eventually (gt_mem_nhds T.small),hl.eventually (gt_mem_nhds (fee_pos T.cut)),
    he.eventually (eventually_ge_atTop 8),he.eventually (eventually_ge_atTop (4/δ))]
    with u hu hL hk ht hs ha hb hc
  have hm : Hinge.size (D*u) ≤ factor k (D*u) := by
    simpa only [pow_one,factor] using pow_le_pow_right₀ (show 1 ≤ Hinge.size (D*u) from hL)
      (show 1 ≤ Flare.power k by unfold Flare.power; omega)
  exact ⟨hu.1,hL,hk,ht,hs,ha,hb.trans hm,(div_le_iff₀ hδ).mp (hc.trans hm)⟩

end Torch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
