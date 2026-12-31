module

public import PCoeff.YewTip

/-! # Heights are inherited along every visit -/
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
namespace Rowan
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}

open Elm

open Yew
variable {B₀ : ℝ} {p₁ : Rows (Fin k)} {v₁ : Space k}


theorem rise (h : Walk q l r) (hp : q.Valid) (hv : ∀ m, 0 < height q v m)
    (hit : i ∈ itinerary l j) : height q v i ≤ height r (undo l v) j := by
  rw [← Traverse.cost_label h hp]
  obtain ⟨A,B,hA,_⟩ := List.eq_append_cons_of_mem hit
  rw [hA,show i::B = [i]++B from rfl,Edge.cost_add,Edge.cost_add,Edge.cost_one]
  exact (le_add_of_nonneg_right (cost_nn hv B)).trans (le_add_of_nonneg_left (cost_nn hv A))

def Beyond (q : Rows (Fin k)) (y v : Space k) (o : Fin k) (l : List (Arrow (Fin k)))
    (i : Fin k) (d R B₀ : ℝ) :=
  i ∉ itinerary l o ∧ ∀ j, i ∈ itinerary l j → B₀*d ≤ y j → ¬ Pier.lit (height q v) j d R

theorem propagate (he : Entrance T x z) (hd : 0 < d) (hR : 0 ≤ R)
    (h : Walk T.row M q) (h' : Walk q l r)
    (hi : Pier.lit (height q (undo M z)) i d R) (hit : i ∈ itinerary l j) :
    Pier.lit (height r (undo (M++l) z)) j d R := by
  rw [undo_append h h']
  exact light hd.le hR (rise h' (h.valid T.standard.1) (he.ahead h) hit) hi

end Rowan

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
