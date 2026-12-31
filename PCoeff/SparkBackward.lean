module

public import PCoeff.SparkDual

/-! # A second losing width after changing the winner -/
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
namespace Spark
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


theorem reverse_rows
    (hq : q = orient σ ((U ++ j::V)++[i]) (B++i::[j])) :
    q = orient (Mirror.side σ) ((B++[i])++[j]) (U++j::([]++(V++[i]))) := by
  cases σ <;> simp [hq,orient,Mirror.side]

theorem backward (hk : 4 ≤ k) (hr : Solitary T.row) (he : Entrance T x z)
    (hu : 0 ≤ u) (h : Walk T.row M q) (hw : Widths M x y)
    (hq : q = orient σ ((U++j::V)++[i]) (B++i::[j]))
    (hl : spanLen (V++[i]) y < y j) (hm : m ∈ V) (hne : m ≠ i)
    (hp : 0 ≤ b) (hs : b < y m) (hc : wallRate T*u ≤ height q (undo M z) j * b) :
    Precision T x z u (y i) b := by
  intro f hf hd
  rcases (abs_nonneg (T.row.jump x ⬝ᵥ f)).eq_or_lt with hf'|hf'
  · exact hf' ▸ hp
  have h₀ := (h.width_iff.mp hw).1
  have ha := he.ahead h j
  have hv := Gate.Deck.suffix hk hr he hu hf h hw rfl hf' (reverse_rows hq) hl
  exact le_of_mul_le_mul_left (dual h₀ hf' ha (hv.trans hc)
    (by simp) (by simp [hm]) hne hd (mul_lt_mul_of_pos_left hs ha)) ha

end Spark

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
