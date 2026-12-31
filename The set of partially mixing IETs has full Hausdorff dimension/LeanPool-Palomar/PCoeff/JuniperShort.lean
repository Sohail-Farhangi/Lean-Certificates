module

public import PCoeff.JuniperLimit
public import PCoeff.JuniperRidge

/-! # Excluding the large-gap alternative at a last active cut -/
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
namespace Juniper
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



theorem short (P₀ : Pivot T H x z f d (Q*u)⁻¹ u wn q M y i)
    (hd : d ≤ T.eps) (hz : z ∈ inlet T.row T.L)
    (hu : Riding.Ria.uniform (product ℝ T.R) b)
    (h₀ : 16*(Q*u)⁻¹*(wallRate T*u) < 1)
    (hl : toll₀ k b ≤ wn 0)
    (hc : Elm.Leak T Q D (wn (12*k+3)) u (widthMap H x) z)
    (h₁ : 2*wallRate T ≤ D) (h₂ : expense k b*wallRate T ≤ D) :
    |q.jump y i| ≤ (4*Elm.prior wn (level q y (height q (undo M z)) i d (Q*u)⁻¹)+1)*d := by
  rcases ridge P₀ hl h₀ with he|⟨j,l,Y,h,hw,_,hj,h₃,h₄⟩
  · exact he
  have h₅ := P₀.path.append h
  have h₆ := Cliff.widen P₀.path P₀.widths h hw
  have hs := P₀.survey
  have h₇ := hc rfl hz hs h₅ h₆ hj h₄.le
  unfold Dust at h₇
  push Not at h₇
  obtain ⟨m,hm,ha⟩ := h₇
  have h₈ : 2*(wallRate T*u) ≤ D*u := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ hs.rate
  have h₉ := limit hj hs hd hu h₅ h₆ h₀ h₃ hm (Pine.extra hj hs h₅ h₆ hm (h₈.trans_lt ha))
  rw [← mul_assoc] at h₉
  exact (ha.not_ge (h₉.le.trans (mul_le_mul_of_nonneg_right h₂ hs.rate))).elim

end Juniper

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
