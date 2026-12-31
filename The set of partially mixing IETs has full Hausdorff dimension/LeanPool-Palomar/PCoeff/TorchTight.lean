module

public import PCoeff.TorchBill

/-! # Separating the numerical bounds for a variable number of turns -/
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


def Tight (T : Shining π) (c : ℝ) :=
  0 < c ∧ c < 1 ∧ wallRate T*c < minimum T ∧ k*(2*wallRate T*amp T)*c < T.eps ∧
  amp T*tariff' T*c ≤ 1

theorem tight_rate (T : Shining π) (hD : 0 < D) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), Tight T (rate D / Hinge.size (D*u)) := by
  have hs := size_top.comp (dilate hD)
  have hh : Tendsto (fun u ↦ rate D/Hinge.size (D*u)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have h₁ := hh.const_mul (wallRate T)
  have h₂ := hh.const_mul (k*(2*wallRate T*amp T))
  have h₃ := hh.const_mul (amp T*tariff' T)
  rw [mul_zero] at h₁ h₂ h₃
  filter_upwards [hs.eventually (eventually_gt_atTop 0),
    hh.eventually (gt_mem_nhds zero_lt_one),h₁.eventually (gt_mem_nhds (Ember.positive T)),
    h₂.eventually (gt_mem_nhds T.small),h₃.eventually (gt_mem_nhds zero_lt_one)]
    with u hu ha hb hc hd
  exact ⟨div_pos (by unfold rate; positivity) hu,ha,hb,hc,hd.le⟩

end Torch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
