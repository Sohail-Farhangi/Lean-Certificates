module

public import PCoeff.BellInspect
public import PCoeff.SparkLocal

/-! # A large displacement is precise modulo the gap of a regular column -/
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
namespace Bell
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


theorem precise (hk : 4 ≤ k) (hr : Solitary T.row) (he : Entrance T x z)
    (hu : 0 ≤ u) (hf : Above T.row x z f (1-u))
    (h : Walk T.row M q) (hw : Widths M x y)
    (hi : (face β q).jump y i = -g) (hg : 0 < g)
    (hb : 4*g ≤ y i) (hs : 4*|T.row.jump x ⬝ᵥ f| ≤ y i)
    (hj : position (face β q).top y j + y j = position (face β q).top y i)
    (hl : b < y j) (hl' : b < g-y j)
    (hc : 4*g*(wallRate T*u) ≤ y i * height q (undo M z) i*b)
    (hn : |(|T.row.jump x ⬝ᵥ f| - n₀*g)| ≤ g/2) :
    |(|T.row.jump x ⬝ᵥ f| - n₀*g)| ≤ b := by
  have hz := source_base T.cut T.standard he.tall
  let d := |(|T.row.jump x ⬝ᵥ f| - n₀*g)|
  have hh := Lilt.either (β:=β) h T.standard.1 hw (slice_normal T.cut he.wide)
    (fun m ↦ (height_le hz.1 m).trans_eq hz.2) (he.ahead h i).le
    (Lilt.fund hk T.standard hr hw.positive he.ind he.pos)
    hi hg hb hs hj hn (min_le_left d (min (y j) (g-y j)))
    ((min_le_right ..).trans (min_le_left ..)) ((min_le_right ..).trans (min_le_right ..)) f
  have hm := (le_add_of_nonneg_left (abs_nonneg _)).trans (rate_bound he hu hf rfl)
  have h₀ := (hh.trans (mul_le_mul_of_nonneg_left hm (by positivity))).trans hc
  exact (min_le_iff.mp (le_of_mul_le_mul_left h₀
    (mul_pos ((h.width_iff.mp hw).1 i) (he.ahead h i)))).resolve_right (lt_min hl hl').not_ge

end Bell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
