module

public import PCoeff.WalnutThin
public import PCoeff.WalnutRadius

/-! # No competing column survives both bounds -/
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
namespace Walnut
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

open Riding.Ports
variable {ε : ℝ}

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}

open Riding.Glen
variable {r₁ : Rows (Fin k)}

open Riding.Alto

open Birch

open Beech Riding.Ria

open Poplar Riding.Dike

open Elm Ash
variable {wn : ℕ → ℝ}

open Yew Rowan
variable {L₀ L₁ L₂ : ℝ}

open Pine
variable {p₁ : Rows (Fin k)} {v₁ : Space k} {H₀ : ℝ}


open Juniper

open Acorn Hazel Maple
variable {P₀ : ℝ} {A₃ E₃ H₃ S₃ : ℝ}

namespace Ground
variable (Z : Ground T H x z f d R u b N₀ D t r J Y j σ)
include Z

theorem impossible (hz : z ∈ inlet T.row T.L) (hp : Pin H x z f δ)
    (ht : δ ≤ d*(height T.row z ⬝ᵥ f))
    (hh : Bell.Wall T a δ R' u 16 N₀ (widthMap H x) z)
    (h : Column T (widthMap H x) z d a u N₀ r J Y j)
    (hl : Pier.lit (height r (undo J z)) j d R)
    (hw : 16*ceilingCost k b N₀*|r.jump Y j| ≤ Y j)
    (hD : tax k b N₀*(2*wallRate T) ≤ E₃) (hB : 2*ceilingArea k b N₀*wallRate T ≤ E₃)
    (hR : k*(2*E₃) ≤ (Speed.length T.L)⁻¹*R') (hR' : 0 ≤ R') : False := by
  have hc := Z.survey
  obtain ⟨o,he⟩ := h.edge
  obtain ⟨ρ,A,B,W,hq⟩ := orient_ends (Z.path.valid T.standard.1) he
  obtain ⟨h₀,h₁,h₂⟩ := taxes k b N₀
  have h₃ := Chestnut.floor k b (tax k b N₀) (12*k+3)
  have h₄ : tax k b N₀*d ≤ Y j :=
    (mul_le_mul_of_nonneg_right h₃ hc.pos.le).trans Z.broad.le
  have h₅ := Rowan.mass hc Z.path hl (zero_le_one.trans h₀) h₄
  obtain ⟨m,_,hm,_,hw₁,hw₂⟩ := Pine.contest hc Z.small hz hp ht Z.uniform hh Z.inside
    h hl (by rw [add_comm]; exact Z.space)
    ((mul_le_mul_of_nonneg_right h₁ hc.pos.le).trans h₄)
    ((mul_le_mul_of_nonneg_right h₂ hc.rate).trans h₅)
    h₁ h₂ h₀ hD hR hR' hq
  have h₆ := zero_lt_one.trans_le Z.tall
  rcases le_or_gt (Y m) D with hy|hy
  · have h₇ := Z.thin hy
    rw [← mul_assoc] at h₇
    exact hm.not_ge (h₇.trans (mul_le_mul_of_nonneg_right hB hc.rate))
  by_cases hW : m ∈ W
  · have hh' := (Z.guard (List.prefix_refl _) Z.path Z.widths).2 _ hy
    have h₇ := hw₁ hW
    rw [Z.high] at h₇
    exact h₇.not_ge (radius_le h₆ h.open_gap hh' hw)
  have h₇ := (hw₂ hW).2
  rw [Z.high] at h₇
  linarith only [mul_lt_mul_of_pos_left hy h₆,Z.form,Z.pay,h₇]

end Ground

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
