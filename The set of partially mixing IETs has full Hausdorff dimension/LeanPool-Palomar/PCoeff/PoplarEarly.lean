module

public import PCoeff.PoplarBarred
public import PCoeff.BowerBefore

/-! # Small total mass in narrow columns at a simultaneous breach -/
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


theorem early (he : Entrance T (widthMap H x) z) (hr : Solitary T.row)
    (hx : x ∈ slice T.R) (hf : Wins H u x z f) (hu : 0 ≤ u)
    (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|) (hd' : d ≤ T.eps)
    (hc : Riding.Ria.uniform (product ℝ T.R) b)
    (hb : Poplar.fare k N₀*d*t ≤ c) (ht : toll k N₀ b*u ≤ c)
    (h : Walk T.row N r) (hw : Widths N (widthMap H x) Y) (hN : N <+: spell H)
    (hj : Ends r j o) (hn : j ≠ o) (h₁ : D < Y j) (h₂ : D < Y o)
    (h₃ : Poplar.fare k N₀*d ≤ Y j) (h₄ : Poplar.fare k N₀*d ≤ Y o)
    (h₅ : toll k N₀ b*u ≤ Y j*(t/2)) (h₆ : toll k N₀ b*u ≤ Y o*(t/2))
    (hh : t < height r (undo N z) j + height r (undo N z) o)
    (hg : Guard D t T.row N (widthMap H x) z)
    (hB : Bower.Bounds T d u a D t c N₀) (hc' : 0 ≤ c) :
    little D Y (height r (undo N z)) < Bank.costFactor k*D*t+k*c := by
  rcases Bower.before he h hw hg hB hc' with h'|⟨i,h'⟩
  · exact h'
  have hD := (hB.pos.trans_le hB.width).le
  have hy := (h.width_iff.mp hw).1
  rcases le_or_gt (t/2) (height r (undo N z) j) with h'₁|h'₁
  · exact (barred he hr hx hf hu hs hd' hc hD hb ht h hw hN hj hn h₁ h₂ h₃
      (h₅.trans (mul_le_mul_of_nonneg_left h'₁ (hy _).le)) h').elim
  exact (barred he hr hx hf hu hs hd' hc hD hb ht h hw hN hj.swap hn.symm h₂ h₁ h₄
    (h₆.trans (mul_le_mul_of_nonneg_left (by linarith only [hh,h'₁]) (hy _).le)) h').elim

end Poplar

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
