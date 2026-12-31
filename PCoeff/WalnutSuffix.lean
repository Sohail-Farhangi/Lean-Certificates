module

public import PCoeff.WalnutExcess

/-! # Small total width in the opposing suffix -/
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

theorem narrow_suffix (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hl : Walk q l r) (hY : Widths l y Y) (hn : l ≠ [])
    (he : Ends q w o) (h₀ : q = orient σ (A++[w]) (B++w::W))
    (hh : W.Nodup) (hb : Bank.thin (barrier k b N₀*d) y W)
    (hm : D ≤ y w - |q.jump y w|) :
    height q (undo M z) w * (y w - |q.jump y w|) ≤ due k b N₀*(wallRate T*u) := by
  have hp := h.valid T.standard.1
  have hv := (h.width_iff.mp hw).1
  have hs := Acorn.points_at hp hv h₀
  have hB := (hp.losing σ).1
  rw [h₀,losing_orient] at hB
  have hf : Bank.facing q w W := ⟨σ,A,B,
    fun h' ↦ hB.disjoint h' List.mem_cons_self,h₀⟩
  have hi := Z.clean.skips hn hl hp hY he Z.broad hf hb
  have hd := Z.survey.pos
  have h₁ : 0 < barrier k b N₀ := by linarith only [barrier_large k b N₀]
  have hg : |q.jump y w| ≤ rounds k b N₀*d := by
    rw [hf.distance hp hv,(Bank.tail_below hv _ _).2.mpr hb]
    exact (Bank.tail_small (mul_pos h₁ hd) y hh).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (rounds_large ..).le hd.le)
  exact Z.excess h hw hl hY he hi hg hs hm

end Ground

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
