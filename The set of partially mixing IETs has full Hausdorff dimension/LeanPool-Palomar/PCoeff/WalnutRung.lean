module

public import PCoeff.WalnutSuffix

/-! # Bounding the payments along any run of the terminal orientation -/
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
variable (Z : Ground T H x z f d R u b N₀ D t r (M++l) Y j σ)
include Z

theorem rung (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hl : Walk q l r) (hY : Widths l y Y)
    (hp' : e::N <+: l) (hN : Walk q (e::N) p) (hX : Widths (e::N) y X)
    (hs : Wren.fixed e.side (e::N)) (he : e.side = σ)
    (hm : D < X m) (hm' : height q (undo M z) m < height p (undo (M++(e::N)) z) m) :
    height p (undo (M++(e::N)) z) m - height q (undo M z) m ≤
      2*height q (undo M z) e.winner + due k b N₀*t := by
  have hp := h.valid T.standard.1
  have hv := (h.width_iff.mp hw).1
  have hc := Z.survey.entrance
  have hv' := undo_cone h T.standard.1 (source_base T.cut T.standard hc.tall).1
  obtain ⟨W,hr⟩ := Wren.data hN hp hX hv' hs
  rw [← undo_append h hN] at hr
  have ht := zero_lt_one.trans_le Z.tall
  by_cases hb : Bank.thin (barrier k b N₀*d) y W
  · have ha := Glow.conserved hN hp hX (undo M z)
    have hh := height_mono hN hp hv'
    rw [← undo_append h hN] at ha hh
    refine Walnut.many hr hp hv (hN.width_iff.mp hX).1 (hc.ahead h) hh ha Z.pos ht
      Z.pay.le (due_large ..) hm hm' ?_
    obtain ⟨A,B,h₀⟩ := hr.shape
    rw [he] at h₀
    have h₁ : Ends q e.winner e.loser := by
      cases hN with
      | cons he _ => exact he.ends
    exact Z.narrow_suffix h hw hl hY (by rintro rfl; simp at hp') h₁ h₀ hr.simple hb
  unfold Bank.thin at hb
  push Not at hb
  obtain ⟨o,ho,ho'⟩ := hb
  have h₀ : M++(e::N) <+: M++l := by
    obtain ⟨J,rfl⟩ := hp'
    exact ⟨J,List.append_assoc ..⟩
  have hh := Z.coarse h₀ (h.append hN) (Cliff.widen h hw hN hX)
  have hw' : X o = y o := hr.widths _ (by rintro rfl; exact hr.alone ho)
  exact competitor hr (hc.ahead h) ho (hh.2 o (by rwa [hw'])) ht (due_large ..) hm'

end Ground

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
