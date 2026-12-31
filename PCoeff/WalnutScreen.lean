module

public import PCoeff.WalnutRung

/-! # Terminal data supply the two uniform controls -/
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

theorem screen :
    Maple.Screen σ D t (due k b N₀) T.row J (widthMap H x) z := by
  constructor
  · intro q M y hM h hw m hm
    obtain ⟨l,rfl,hl⟩ := h.rest Z.path hw Z.widths hM.length_le
    exact Z.wing_le h hw hl (Cape.later h hw hl Z.widths) hm
  intro q M y p e N X hp h hw hN hX hs he m hm hm'
  obtain ⟨L,hL⟩ := hp
  rw [List.append_assoc] at hL
  subst J
  obtain ⟨l,hh,hl⟩ := h.rest Z.path hw Z.widths
    (by simp [List.length_append])
  cases List.append_cancel_left hh
  exact Z.rung h hw hl (Cape.later h hw hl Z.widths) (List.prefix_append ..) hN hX hs he hm hm'

theorem guard :
    Bank.Trove.Guard D (Willow.capK k (due k b N₀)*t) T.row J (widthMap H x) z := by
  have hc := Z.survey.entrance
  have hz := source_base T.cut T.standard hc.tall
  have hh := hc.ahead (Walk.nil T.row)
  rw [show undo [] z = z by simp [undo,product]] at hh
  exact Z.screen.guard T.standard.1 hz.1 hh (fun _ ↦ (height_le hz.1 _).trans_eq hz.2)
    (zero_le_one.trans (due_large ..)) Z.tall

end Ground

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
