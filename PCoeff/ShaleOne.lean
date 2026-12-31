module

public import PCoeff.ShaleDisperse

/-! # A broad high column controls at least one whole row off its own label -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Cliff
variable {E₀ : ℝ}


open Gate.Deck

theorem one_row (hh : RowCosts p y z d b) (hc : z ∈ cone p) (hy : ∀ j, 0 < y j)
    (hw : WindowCost p y z d t R b) (hR : 0 ≤ R) (hb : 0 ≤ b) (hd : 0 < d)
    (he : 2*R*b < 1) (hi : 1 ≤ R*(height p z i*d)) (hl : d ≤ y i) :
    ∃ σ, 1 ≤ 2*R*(wing σ p z i*d) ∧
      ∀ m, i ≠ m → wing σ p z m * y m ≤ tariff R*b := by
  have ha : 1 ≤ 2*R*(wing .top p z i*d) ∨ 1 ≤ 2*R*(wing .bottom p z i*d) := by
    rw [parts .top,show Mirror.side .top = .bottom from rfl] at hi
    by_contra! h
    linarith only [h.1,h.2,hi]
  rcases ha with h|h
  · exact ⟨.top,h,fun _ ↦ disperse hh hc hy hw hR hb hd he h hl⟩
  exact ⟨.bottom,h,fun _ ↦ disperse hh hc hy hw hR hb hd he h hl⟩

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
