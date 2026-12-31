module

public import PCoeff.CapeLower

/-! # How many full turns of a large column fit -/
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
namespace Cape
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}


theorem rounds (hd : 0 < D) (hc : 0 < c) (ht : c ≤ t)
    (hg' : g ≤ k*D) (ha : Bank.cap k D t < (b-D)*c) :
    ∃ n : ℕ, t ≤ n*c ∧ n*g < b-D := by
  let n := ⌈t/c⌉₊
  refine ⟨n,(div_le_iff₀ hc).mp (Nat.le_ceil _),?_⟩
  have hn : (n:ℝ) < t/c+1 := Nat.ceil_lt_add_one (div_nonneg (hc.le.trans ht) hc.le)
  have hn' : n*c ≤ 2*t := by
    have hh := mul_lt_mul_of_pos_right hn hc
    rw [add_mul,div_mul_cancel₀ _ hc.ne',one_mul] at hh
    linarith only [ht,hh]
  apply lt_of_mul_lt_mul_right _ hc.le
  unfold Bank.cap at ha
  linarith only [ha,mul_le_mul hg' hn' (by positivity) (by positivity),mul_pos hd (hc.trans_le ht)]

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
