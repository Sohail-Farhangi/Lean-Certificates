module

public import PCoeff.BoomRidge

/-! # A comparison along a single pole cannot return inside a second tower -/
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
namespace Pier
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom


theorem same (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y) (hs : Simple q)
    (hg : 0 < |q.jump y i|) (hm : multiple q (undo M (pole M i)) j) : i = j := by
  have hv := solid h hp hg
  apply hs
  intro v
  have ht := (identical h hp hw hv hm (product ℝ M *ᵥ v)).2
  rwa [Strand.vertical h hp,cancel' h] at ht

theorem sign (h : Walk p M q) (hp : p.Valid)
    (ht : Terminal q.top i ∨ Terminal q.bottom i) : Signed q (undo M (pole M i)) := by
  apply Deck.power_sign (h.valid hp) ht
  refine ⟨1,Nat.one_pos,?_⟩
  rw [pole,cancel' h,Nat.cast_one,one_smul]

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
