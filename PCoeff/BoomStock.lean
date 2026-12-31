module

public import PCoeff.BoomCarried

/-! # Using one excess budget at all successor cuts -/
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
namespace Boom
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}


def stock (δ : ℝ) (y v : Space k) := v ⬝ᵥ excess δ y

theorem stock_le (hδ : 0 ≤ δ) (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hz : ∀ m, 0 < height p z m) :
    stock δ y (height q (undo M z)) ≤ stock δ x (height p z) := by
  rw [stock,undo_height h hp,← dotProduct_mulVec]
  exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (carried hδ h hw m) (hz m).le

theorem single_le (hv : ∀ m, 0 < v m) (i : Fin k) :
    v i * (y i-δ) ≤ stock δ y v :=
  (mul_le_mul_of_nonneg_left (le_max_left _ 0) (hv _).le).trans
    (Finset.single_le_sum (f:=fun m ↦ v m * excess δ y m)
      (fun m _ ↦ mul_nonneg (hv m).le (le_max_right _ _)) (Finset.mem_univ i))

theorem stock_upper (hv : ∀ m, 0 < v m) (hδ : δ' ≤ δ) (hb : 0 ≤ b)
    (hh : ∀ m, v m*(y m-δ') ≤ b) : stock δ y v ≤ k*b := by
  unfold stock dotProduct
  apply le_trans (b:=∑ _m : Fin k, b) _ (by simp)
  apply Finset.sum_le_sum
  intro m _
  rw [excess,mul_max_of_nonneg _ _ (hv m).le,mul_zero]
  exact max_le ((mul_le_mul_of_nonneg_left (sub_le_sub_left hδ _) (hv _).le).trans (hh m)) hb

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
