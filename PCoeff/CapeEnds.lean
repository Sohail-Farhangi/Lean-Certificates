module

public import PCoeff.CapeHigh

/-! # Cost left at a cut with a small width excess -/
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


theorem ending (hv : Bank.Safe D t y v) (hd : 0 ≤ D) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (he : ∀ m, v m * (y m-D) ≤ b) :
    Bank.purse D t y v ≤ k*b := by
  unfold Bank.purse
  apply le_trans (b:=∑ _m : Fin k, b) _ (by simp)
  apply Finset.sum_le_sum
  intro m _
  rw [Bank.coin]
  split
  next h =>
    have hr : 0 ≤ Bank.room k D := by unfold Bank.room; positivity
    exact (sub_le_self _ (mul_nonneg hr (by linarith only [ht,hv.2 m h]))).trans
      (by rw [mul_comm]; exact he m)
  exact hb

theorem beginning (he : Entrance T x z) (hd : 0 < D) (ht : 1 ≤ t) :
    (Speed.length T.L)⁻¹ ≤ Bank.purse D t x (height T.row z) + Bank.entrance k D t := by
  have hz := source_base T.cut T.standard he.tall
  have ha := (area_normal T.cut T.standard he.wide he.tall).1
  rw [dotProduct_comm] at ha
  exact ha.trans (Bank.init_le hd (zero_lt_one.trans_le ht) he.pos
    (fun i ↦ ((height_le hz.1 i).trans_eq hz.2).trans ht))

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
