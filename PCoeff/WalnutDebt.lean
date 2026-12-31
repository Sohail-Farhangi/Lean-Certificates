module

public import PCoeff.WalnutResidue
public import PCoeff.WalnutExcess

/-! # Prohibiting a large reserve payment before the start of the last sweep -/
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

theorem debt (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hl : Walk q l r) (hY : Widths l y Y) (hn : l ≠ [])
    (he : Ends q m o) (hm : D < y m)
    (hg : |q.jump y m| = Bank.tails D q y) (hg' : |q.jump y m| ≤ k*D)
    (hh : height q (undo M z) m ≤ ceilingCost k b N₀*t) :
    (y m-D)*height q (undo M z) m ≤ billCost k b N₀*(wallRate T*u) := by
  have hc := Z.survey
  have hpos := hc.entrance.ahead h m
  have ht := zero_lt_one.trans_le Z.tall
  have hv := mul_pos ht Z.pos
  have hE : 0 < wallRate T*u := by linarith only [Z.form,hv]
  have h₁ := mul_le_mul_of_nonneg_right (sub_le_self (y m) Z.pos.le) hpos.le
  rcases le_or_gt (y m) (2*(k*D)) with hy|hy
  · have h₂ : 8*k*ceilingCost k b N₀ ≤ billCost k b N₀ := le_max_right ..
    refine h₁.trans ((mul_le_mul hy hh hpos.le
      (le_trans ((h.width_iff.mp hw).1 m).le hy)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ hE.le)
    linarith only [congrArg (fun a : ℝ ↦ 2*k*ceilingCost k b N₀*a) Z.form]
  have hd : D < Y j := by
    have h₂ := mul_le_mul_of_nonneg_right (barrier_large k b N₀) hc.pos.le
    linarith only [Z.broad,Z.narrow,h₂,hc.pos]
  have hi := Z.clean.omitted hn hl (h.valid T.standard.1) hY he hd hg
  have h₂ := Acorn.charges hc h hw hl hY hi Z.space Z.spin
  rw [Z.high] at h₂
  have h₃ := residue_bound h₂ ht Z.form Z.narrow hm (hg'.trans Z.tiny)
    (by linarith only [hg',hy]) hE
    (undo_cone h T.standard.1 (source_base T.cut T.standard hc.entrance.tall).1)
  have h₄ := le_mul_of_one_le_left hc.rate (one_le_two.trans (wallRate_large T).le)
  have h₅ : y m*height q (undo M z) m ≤ toll₀ k b*(2*(wallRate T*u)) := by
    rcases le_total (y m) d with hm'|hm'
    · rw [min_eq_left hm',mul_comm] at h₃
      exact h₃.trans (le_mul_of_one_le_left (by positivity) (tolls ..).1)
    rw [min_eq_right hm'] at h₃
    exact Walnut.omitted (N₀:=k) hc Z.small Z.uniform h hw hl hY Z.inside he hi
      (hg'.trans (mul_le_mul_of_nonneg_left Z.narrow (Nat.cast_nonneg k)))
      Z.wide Z.price h₃ (by linarith only [h₄,hE])
  refine (h₁.trans h₅).trans ?_
  rw [← mul_assoc,mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) hE.le

end Ground

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
