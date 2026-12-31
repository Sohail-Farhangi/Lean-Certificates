module

public import PCoeff.BowerCeiling

/-! # Selection of two different broad columns without a time bound -/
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


theorem two (hh : Bell.Wall T a δ R u J₀ N₀ (widthMap H x) z)
    (hx : x ∈ slice T.R) (hz : z ∈ inlet T.row T.L)
    (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hp : Pin H x z f δ) (ht : δ ≤ d*(height T.row z ⬝ᵥ f))
    (hJ : 16 ≤ J₀) (hb : Bounds T d u a D t b N₀)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hg : Guard D t T.row M (widthMap H x) z) (h₀ : 0 ≤ b₂)
    (hn : ∀ i, height q (undo M z) i * (y i-D) ≤ b₂)
    (h₁ : 0 ≤ b) (h₂ : b ≤ c) (h₃ : k*c + ε ≤ height T.row z ⬝ᵥ widthMap H x)
    (h₄ : k*(2*ε) ≤ (height T.row z ⬝ᵥ widthMap H x)*(R*u))
    (h₅ : k*b + (Bank.costFactor k*D*t + k*b₂) ≤ ε) (h₆ : b ≤ k*c) :
    ∃ i j, i ≠ j ∧ Sweep T (widthMap H x) z d a u N₀ M D t c i ∧
      Sweep T (widthMap H x) z d a u N₀ M D t b j := by
  have hd := hb.pos.trans_le hb.width
  have ht' := zero_lt_one.trans_le hb.time
  have h₇ := account he h hw hg hd hb.time h₀ hn
  have ha := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) h₁
  have h₈ : 0 ≤ ε :=
    (show 0 ≤ k*b + (Bank.costFactor k*D*t + k*b₂) by unfold Bank.costFactor; positivity).trans h₅
  have h₉ : b ≤ height T.row z ⬝ᵥ widthMap H x - ε := by linarith only [h₃,h₆]
  obtain ⟨i,j,hij,hi,hj⟩ := Bank.Trove.pair h T.standard.1 hw hg hd ht' (h₁.trans h₂) h₁
    (h₁.trans h₉)
    (lt_of_le_of_lt (by linarith only [ha,h₃,h₅]) h₇)
    (lt_of_le_of_lt (by linarith only [h₅]) h₇)
    (fun i ↦ Bower.ceiling hh hx hz he hf hs hp ht hJ hb h₉ h₈ h₄ le_rfl)
  exact ⟨i,j,hij,hb.materialize he h₂ hi,hb.materialize he le_rfl hj⟩

end Bower

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
