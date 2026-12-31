module

public import PCoeff.AlderTop
public import PCoeff.AlderBottom

/-! # A nearly isolated terminal pair leaves small area on every other broad label -/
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
namespace Alder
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


theorem bound (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (he : Entrance T (widthMap H x) z) (hu : 0 ≤ u)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hd : 0 < d) (hd' : d ≤ T.eps) (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hb : continued q y b) (hl : Terminal q.top i ∨ Terminal q.bottom i)
    (hg : 4*d ≤ |q.jump y i|) (hg' : |q.jump y i|+4*d ≤ y i)
    (hc : Riding.Dike.Close q y i m (d/16)) (hn : i ≠ m) (hi : i ≠ j) (hj : m ≠ j)
    (hh : Riding.Fennel.rate b*u < d*height q (undo M z) i)
    (hw' : 16*d ≤ y j) :
    y j*height q (undo M z) j < 32*u := by
  have h₀ := (T.toChanneled.bounds he.wide he.tall).2.2.2
  have h₁ : 0 ≤ Riding.Fennel.rate b := by
    unfold Riding.Fennel.rate
    nlinarith only [sq_nonneg b]
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ h₁) hu
  rw [mul_one] at h₂
  have h₃ := h₂.trans_lt hh
  have hy := (h.width_iff.mp hw).1
  have hp := h.valid T.standard.1
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 32)) hu
  rw [mul_one] at h₄
  apply lt_of_lt_of_le _ h₄
  rcases hl with hl|hl
  · exact Alder.top he hf hs hd' h hw hb ⟨hp,hy,hl,hd,hg,hg'⟩ hc hn hi hj h₃ hw'
  have h₅ : |(Shape.turn q).jump y i| = |q.jump y i| := by rw [Bend.jump,Pi.neg_apply,abs_neg]
  exact Alder.bottom hk ht hr he hf hs hd' h hw hb ⟨Shape.valid_turn hp,hy,hl,hd,
    by rwa [h₅],by rwa [h₅]⟩ hc hn hi hj h₃ hw'

end Alder

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
