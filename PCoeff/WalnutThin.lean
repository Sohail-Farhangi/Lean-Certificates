module

public import PCoeff.WalnutBudget
public import PCoeff.WalnutLast

/-! # Area of the narrow columns at the trimmed chart -/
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

theorem thin (hm : Y m ≤ D) :
    Y m * height r (undo J z) m ≤ 2*ceilingArea k b N₀*(wallRate T*u) := by
  have hv := mul_pos (zero_lt_one.trans_le Z.tall) Z.pos
  have hE : 0 < wallRate T*u := by linarith only [Z.form,hv]
  have h₁ := mul_le_mul_of_nonneg_right (area_large k b N₀) hE.le
  have hc := Z.survey.entrance
  rw [mul_assoc]
  cases J using List.reverseRecOn with
  | nil =>
    have hh := Z.path
    cases hh
    have h₀ := source_base T.cut T.standard hc.tall
    rw [show undo [] z = z by simp [undo,product]]
    have hy := Z.widths.2
    have hY := Z.widths.positive m
    rw [hy] at hY
    have h₂ := (height_le h₀.1 m).trans_eq h₀.2
    have h₃ := mul_le_of_le_one_right hY.le h₂
    linarith only [h₁,h₃,Z.form,Z.pos,hm,le_mul_of_one_le_left Z.pos.le Z.tall,hE]
  | append_singleton M e =>
    obtain ⟨q,y,h,hw,h',hw'⟩ := Maple.slice_path Z.path Z.widths
    have hb := Z.budget h hw (List.prefix_append ..) (by simp)
    rw [undo_append h h']
    cases h' with
    | cons he hnil =>
      cases hnil
      obtain ⟨v,hv',hY⟩ := hw'
      obtain rfl := hY.2
      exact Walnut.last he (h.valid T.standard.1) hv' (hc.ahead h) hb
        (by linarith only [h₁,hE]) hm

end Ground

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
