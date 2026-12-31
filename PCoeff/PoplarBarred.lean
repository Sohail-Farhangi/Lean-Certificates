module

public import PCoeff.PoplarExclude

/-! # The old sweep is spent when both terminals are wide -/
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
namespace Poplar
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


theorem away (hp : p.Valid) (he : Ends p i m)
    (hg : |p.jump x i| = Bank.tails D p x)
    (h : Walk p l r) (hw : Widths l x Y)
    (hj : Ends r j o) (hn : j ≠ o) (h₁ : D < Y j) (h₂ : D < Y o) : i ≠ j := by
  rintro rfl
  exact h₁.not_ge (Bank.Trove.spent hp he hg h hw hj.swap hn h₂)

theorem barred (he : Entrance T (widthMap H x) z) (hr : Solitary T.row)
    (hx : x ∈ slice T.R) (hf : Wins H u x z f) (hu : 0 ≤ u)
    (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|) (hd' : d ≤ T.eps)
    (hc : Riding.Ria.uniform (product ℝ T.R) b) (hD : 0 ≤ D)
    (hb : Poplar.fare k N₀*d*t ≤ c) (ht : toll k N₀ b*u ≤ c)
    (h : Walk T.row N r) (hw : Widths N (widthMap H x) Y) (hN : N <+: spell H)
    (hj : Ends r j o) (hn : j ≠ o) (h₁ : D < Y j) (h₂ : D < Y o)
    (hj' : Poplar.fare k N₀*d ≤ Y j)
    (ha : toll k N₀ b*u ≤ Y j*height r (undo N z) j)
    (h₀ : Bower.Sweep T (widthMap H x) z d a u N₀ N D t c i) : False := by
  obtain ⟨q,M,y,hM,hI,hy,hg,hh,hx'⟩ := h₀
  obtain ⟨l,rfl,hL⟩ := hI.path.rest h hI.widths hw hM.length_le
  have hY := Cape.later hI.path hI.widths hL hw
  obtain ⟨m,hm⟩ := hI.edge
  have hi := away (hI.path.valid T.standard.1) hm hg hL hY hj hn h₁ h₂
  have hpos := he.ahead hI.path i
  have hc₀ : c < y i*height q (undo M z) i :=
    hx'.trans_le (mul_le_mul_of_nonneg_right (sub_le_self _ hD) hpos.le)
  have hw' : Poplar.fare k N₀*d ≤ y i := by
    apply le_of_mul_le_mul_right _ hpos
    refine (mul_le_mul_of_nonneg_left hh ?_).trans (hb.trans hc₀.le)
    unfold Poplar.fare
    rw [hs]
    positivity
  exact ha.not_gt (Poplar.exclude he hr hx hf hu hs hd' hc hI.path hI.widths hm hg hI.gap
    hw' (ht.trans hc₀.le) hL hY hN hi h₁ hj')

end Poplar

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
