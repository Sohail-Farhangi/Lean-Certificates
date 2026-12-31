module

public import PCoeff.YewTip

/-! # Scales growing fast enough to accommodate any fixed rule -/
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


def steps (φ : ℝ → ℝ) : ℕ → ℝ
  | 0 => max 16 (φ 12)
  | n+1 => max (4*steps φ n) (φ (steps φ n))

theorem step_low (φ : ℝ → ℝ) (n : ℕ) : 16 ≤ steps φ n := by
  induction n with
  | zero => rw [steps]; exact le_max_left ..
  | succ n ih =>
    rw [steps]
    exact le_trans (by linarith only [ih] : 16 ≤ 4*steps φ n) (le_max_left ..)

theorem ladder (φ : ℝ → ℝ) : Elm.Scale (steps φ) := by
  have hh (n) : 4*steps φ n ≤ steps φ (n+1) := by
    conv_rhs => rw [steps]
    exact le_max_left ..
  have ht : Monotone (steps φ) :=
    monotone_nat_of_le_succ fun n ↦ by linarith only [hh n,step_low φ n]
  exact ⟨fun n ↦ by linarith only [step_low φ n],fun n _ hn ↦ (hh n).trans (ht hn)⟩

theorem rule (φ : ℝ → ℝ) (n : ℕ) : φ (prior (steps φ) n) ≤ steps φ n := by
  cases n with
  | zero => exact le_max_right (16:ℝ) (φ 12)
  | succ n =>
    simp only [Elm.prior,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    conv_rhs => rw [steps]
    exact le_max_right ..

end Rowan

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
