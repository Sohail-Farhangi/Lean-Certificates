module

public import PCoeff.PineBounds

/-! # A long run gives a short suspension product -/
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
namespace Pine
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


theorem small (ha : 0 < a) (hd : 0 < d) (ht : 0 < t) (hg : g ≤ N₀*d)
    (hy : (((N₀:ℝ)+1)/a)*d ≤ b) (hh : b*t ≤ 1) : g*t < a := by
  have hb : ((N₀:ℝ)+1)*d ≤ b*a := by
    rw [div_mul_eq_mul_div] at hy
    exact (div_le_iff₀ ha).mp hy
  calc
    g*t < (((N₀:ℝ)+1)*d)*t :=
      mul_lt_mul_of_pos_right (by linarith only [hd,hg]) ht
    _ ≤ b*a*t := mul_le_mul_of_nonneg_right hb ht.le
    _ = b*t*a := by ring
    _ ≤ a := mul_le_of_le_one_left ha.le hh

theorem area (he : Entrance T x z) (h : Walk T.row M q) (hw : Widths M x y) (i : Fin k) :
    y i*height q (undo M z) i ≤ 1 := by
  have ht := (area_normal T.cut T.standard he.wide he.tall).2
  rw [← conserved h T.standard.1 hw z,dotProduct_comm] at ht
  have hy := (h.width_iff.mp hw).1
  exact (Finset.single_le_sum (f:=fun m ↦ y m*height q (undo M z) m)
    (fun m _ ↦ mul_nonneg (hy m).le (he.ahead h m).le) (Finset.mem_univ i)).trans ht

end Pine

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
