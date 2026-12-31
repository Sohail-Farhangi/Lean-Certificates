module

public import PCoeff.BowerTwo
public import PCoeff.BowerBounds

/-! # A second column on any guarded segment with small width excess -/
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
namespace Bower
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


theorem Terms.two (hT : Terms T B₀ Q₀ U₀ A₂ E₂ R N₀)
    (hS : Stage T Q₀ U₀ A₂ E₂ a u N₀)
    (hh : Bell.Wall T a δ R u 16 N₀ (widthMap H x) z)
    (hx : x ∈ slice T.R) (hz : z ∈ inlet T.row T.L)
    (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hp : Pin H x z f δ) (ht : δ ≤ d*(Suspend.height T.row z ⬝ᵥ f))
    (hb : Bounds T d u a (B₀*d) (Q₀*u/d) (U₀*u) N₀)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hg : Guard (B₀*d) (Q₀*u/d) T.row M (widthMap H x) z)
    (hn : ∀ i, Suspend.height q (undo M z) i * (y i-B₀*d) ≤ 2*(wallRate T*u)) :
    ∃ i j, i ≠ j ∧ Sweep T (widthMap H x) z d a u N₀ M (B₀*d) (Q₀*u/d) A₂ i ∧
      Sweep T (widthMap H x) z d a u N₀ M (B₀*d) (Q₀*u/d) (U₀*u) j := by
  have ha := (area_normal T.cut T.standard he.wide he.tall).1
  have hz' := zero_le_two.trans (wallRate_large T).le
  have hU := mul_nonneg (hz'.trans hT.height) hS.1.le
  refine Bower.two hh hx hz he hf hs hp ht le_rfl hb h hw hg
    (mul_nonneg zero_le_two (mul_nonneg hz' hS.1.le)) hn hU hS.2.2.1
    (hS.2.2.2.trans ha) ?_ (hT.expenses hS.1.le hb.pos)
    (hS.2.2.1.trans (le_mul_of_one_le_left hT.size.le hT.many))
  have hR := zero_le_one.trans hT.fee
  linarith only [mul_le_mul_of_nonneg_right hT.rival hS.1.le,
    mul_le_mul_of_nonneg_right ha (mul_nonneg hR hS.1.le)]

end Bower

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
