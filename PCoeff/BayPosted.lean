module

public import PCoeff.BayBill

/-! # Terminal pairs at the original chart and at its auxiliary chart -/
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


structure Rotation (p : Rows (Fin k)) (i j : Fin k) (A B C D₁ : List (Fin k))
    (x z : Space k) (d R : ℝ) : Prop where
  rows : Wharf p i j A B C D₁
  high : 1 ≤ R * (height p z i * d)
  broad : d ≤ x j
  lap : d + spanLen (D₁++[j]) x ≤ x i

def Turns (q : Rows (Fin k)) (x z : Space k) (d R : ℝ) :=
  ∃ β i j A B C D₁, Rotation (face β q) i j A B C D₁ x (direct β z) d R

structure Posted (T : Shining π) (p : Rows (Fin k)) (i j : Fin k) (A B C D₁ : List (Fin k))
    (x z y v : Space k) (s R u : ℝ) : Prop where
  rolls : Rotation p i j A B C D₁ x z |s| R
  rise : Rise p i j A B C D₁ x z y v |s|
  cone : z ∈ Suspend.cone p
  after : v ∈ Suspend.cone p
  pos : ∀ m, 0 < x m
  pos' : ∀ m, 0 < y m
  tall : ∀ m, 0 < height p z m
  base : (Speed.length T.L)⁻¹ ≤ height p z ⬝ᵥ x
  unit : height p z ⬝ᵥ x ≤ 1
  probe : Gully.Check p y v s u
  costs : RowCosts p y v |s| (wallRate T*u)
  bill : ∃ t, WindowCost p x z |s| t R (wallRate T*u)
  nonzero : 0 < |s|
  rate : 0 ≤ R
  positive : 0 < u
  small : 2*R*wallRate T*u < 1

theorem Rotation.cover (hr : Rotation p i j A B C D₁ x z d R)
    (hx : ∀ m, 0 < x m) (hd : 0 < d) : x j ≤ x i := by
  have he := hr.lap
  have ht : 0 ≤ spanLen D₁ x := by
    unfold spanLen
    exact List.sum_nonneg fun a ha ↦ by
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp ha
      exact (hx m).le
  simp [spanLen] at he ht
  linarith

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
