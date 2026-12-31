module

public import PCoeff.WillowConserve

/-! # The finite stage either decreases or carries the same payment rule -/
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
namespace Willow
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

theorem compare_stage (hw : y ≤ x) (hv : v ≤ z)
    (hr : Holds D t x y v z → ready σ D t x v l → ready σ D t y z J) :
    stage σ D t y z J < stage σ D t x v l ∨
    stage σ D t y z J = stage σ D t x v l ∧ Holds D t x y v z ∧
      (ready σ D t y z J → ready σ D t x v l) := by
  rcases conserve hw hv D t with hd|⟨hd,h⟩
  · left; unfold stage; split_ifs <;> omega
  by_cases hl : ready σ D t x v l
  · right
    refine ⟨?_,h,fun _ ↦ hl⟩
    simp [stage,hd,hl,hr h hl]
  by_cases hj : ready σ D t y z J
  · left; simp [stage,hd,hl,hj]
  right
  exact ⟨by simp [stage,hd,hl,hj],h,fun hh ↦ (hj hh).elim⟩

end Willow

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
