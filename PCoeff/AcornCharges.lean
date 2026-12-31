module

public import PCoeff.AcornPoints
public import PCoeff.LarchReflected

/-! # The three bounds furnished by a terminal strip -/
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
namespace Acorn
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

structure Charges (σ : Side) (q : Rows (Fin k)) (y v : Space k)
    (i : Fin k) (t d b : ℝ) : Prop where
  flag : min t (wing (Mirror.side σ) q v i) * min (y i) d ≤ b
  residual : 0 ≤ min (y i) d - |q.jump y i| →
    min t (height q v i) * (min (y i) d - |q.jump y i|) ≤ b
  space : ∀ {a}, 0 ≤ a → a ≤ d → points σ (q.jump y i) → a + |q.jump y i| ≤ y i →
    min t (height q v i) * a ≤ b

theorem charges (hc : Survey T H x z f d R u)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hl : Walk q l r) (hY : Widths l y Y)
    (hi : i ∉ PMix.Rauzy.itinerary l j) (hj : d + |r.jump Y j| ≤ Y j)
    (hs : points σ (r.jump Y j)) :
    Charges σ q y (undo M z) i (height r (undo (M++l) z) j) d (wallRate T*u) := by
  have he := hc.entrance
  have hz := source_base T.cut T.standard he.tall
  have hd := hc.pos
  rw [hc.shift] at hd hj ⊢
  have hg := (Coil.funded hc.size T.standard hc.solitary T.standard hw.positive he.ind he.pos
    (abs_pos.mp hd) f).1
  have hh := (le_add_of_nonneg_left hd.le).trans (rate_bound he hc.rate hc.win.2 rfl)
  have hX := Cliff.widen h hw hl hY
  have ht (m) : height T.row z m ≤ 1 := (height_le hz.1 m).trans_eq hz.2
  cases σ
  · change r.jump Y j ≤ 0 at hs
    rw [abs_of_nonpos hs,← sub_eq_add_neg] at hj
    refine ⟨(Larch.upper h T.standard.1 hw hl hY hX hz.1 ht hg hi hs hj).trans hh,
      fun ha ↦ (Larch.residual h T.standard.1 hw hl hY hX hz.1 ht hg hi hs hj ha).trans hh,?_⟩
    intro a ha ha' hs' hb
    rw [abs_of_nonpos (show q.jump y i ≤ 0 from hs'),← sub_eq_add_neg] at hb
    exact (Larch.clearance h T.standard.1 hw hl hY hX hz.1 ht hg hi hs hj ha ha' hs' hb).trans hh
  change 0 ≤ r.jump Y j at hs
  rw [abs_of_nonneg hs] at hj
  refine ⟨(Larch.lower h T.standard.1 hw hl hY hX hz.1 ht hg hi hs hj).trans hh,
    fun ha ↦ (Larch.reflected h T.standard.1 hw hl hY hX hz.1 ht hg hi hs hj ha).trans hh,?_⟩
  intro a ha ha' hs' hb
  rw [abs_of_nonneg (show 0 ≤ q.jump y i from hs')] at hb
  exact (Larch.flipped h T.standard.1 hw hl hY hX hz.1 ht hg hi hs hj ha ha' hs' hb).trans hh

end Acorn

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
