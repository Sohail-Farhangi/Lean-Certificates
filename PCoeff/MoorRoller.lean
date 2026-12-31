module

public import PCoeff.MoorFacing

/-! # Uniform bounds for the terminal projection tests -/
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


def roller (k : ℕ) (R : ℝ) := max 2 (max R (2*k*R))

theorem roller_two (k : ℕ) (R : ℝ) : 2 ≤ roller k R := le_max_left ..
theorem roller_self (k : ℕ) (R : ℝ) : R ≤ roller k R :=
  (le_max_left _ _).trans (le_max_right ..)

theorem Facing.ends (hf : Facing q y v i j d R u)
    (hy : ∀ m, 0 < y m) (hc : v ∈ cone q) (hA : height q v ⬝ᵥ y ≤ 1) :
    (height q v i + height q v j) * d ≤ 2 := by
  have hh (m) (hm : d ≤ y m) : height q v m * d ≤ 1 :=
    (mul_le_mul_of_nonneg_left hm (height_nn hc m)).trans
      ((Finset.single_le_sum (f:=fun n ↦ height q v n * y n)
        (fun n _ ↦ mul_nonneg (height_nn hc n) (hy n).le) (Finset.mem_univ m)).trans hA)
  rw [add_mul]
  exact (add_le_add (hh _ hf.left) (hh _ hf.right)).trans_eq one_add_one_eq_two

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
