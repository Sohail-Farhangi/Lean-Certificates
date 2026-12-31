module

public import PCoeff.ElmFacing
public import PCoeff.AlderBound

/-! # The two gap bounds imply closeness in both rows -/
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
namespace Elm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}


theorem at_end (he : Ends q i j) : Terminal q.top i ∨ Terminal q.bottom i := by
  obtain ⟨σ,A,B,h⟩ := he
  exact Cliff.terminal h

theorem one_end (hp : q.Valid) (he : Ends q i j) (ha : |q.jump y i| - y j < d) :
    (∑ m, y m) ≤ position q.top y i + (y i + y j + d) ∧
    (∑ m, y m) ≤ position q.bottom y i + (y i + y j + d) := by
  change |position q.bottom y i - position q.top y i| - y j < d at ha
  have h₁ := abs_nonneg (position q.bottom y i - position q.top y i)
  obtain ⟨h₂,h₃⟩ := abs_lt.mp (sub_lt_iff_lt_add.mp ha)
  rcases at_end he with ht|ht
  · have h₄ := ht.total hp.1 (fun m ↦ (hp.2.2 m).1) y
    constructor <;> linarith only [ha,h₁,h₂,h₃,h₄]
  have h₄ := ht.total hp.2.1 (fun m ↦ (hp.2.2 m).2) y
  constructor <;> linarith only [ha,h₁,h₂,h₃,h₄]

theorem close (hp : q.Valid) (he : Ends q i j) (ha : |q.jump y i| - y j < d)
    (hb : |q.jump y j| - y i < d) : Riding.Dike.Close q y i j d := by
  rintro m (rfl|rfl)
  · exact one_end hp he ha
  rw [add_comm (y i) (y m)]
  exact one_end hp he.swap hb

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
