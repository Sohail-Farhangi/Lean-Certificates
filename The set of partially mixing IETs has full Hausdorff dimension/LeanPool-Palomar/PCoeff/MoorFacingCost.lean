module

public import PCoeff.MoorSquare

/-! # Area and width bounds at a standard last wide cut -/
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

theorem one_width (hc : z ∈ cone p) (hx : ∀ m, 0 < x m) (hd : 0 ≤ d)
    (ha : height p z ⬝ᵥ x ≤ 1) (hh : 1 ≤ R*(height p z m*d))
    (hr : 0 ≤ R) : x m ≤ R*d := by
  have he : height p z m * x m ≤ 1 := (Finset.single_le_sum
    (f:=fun i ↦ height p z i*x i) (fun i _ ↦ mul_nonneg (height_nn hc i) (hx i).le)
    (Finset.mem_univ m)).trans ha
  linarith only [mul_le_mul_of_nonneg_right hh (hx m).le,
    mul_le_mul_of_nonneg_left he (mul_nonneg hr hd)]


theorem SquareEnd.facing (hh : SquareEnd q y v i j d R)
    (hq : q.Valid) (hd : 0 < d) (hR : 0 ≤ R) (hu : 0 < u)
    (hy : ∀ m, 0 < y m) (hc : v ∈ cone q) (hA : height q v ⬝ᵥ y ≤ 1)
    (hr : RowCosts q y v d (wallRate T*u))
    (ht : WindowCost q y v d t R (wallRate T*u)) (hb : 2*R*wallRate T*u < 1) :
    Facing q y v i j d (levy T R) u := by
  obtain ⟨A,B,h₁,h₂⟩ := hh.standard
  have he : R*d ≤ levy T R*d := mul_le_mul_of_nonneg_right (le_max_left ..) hd.le
  refine ⟨hh.different,⟨j::A,h₁⟩,⟨i::B,h₂⟩,hh.left,hh.right,
    (one_width hc hy hd.le hA hh.high₁ hR).trans he,
    (one_width hc hy hd.le hA hh.high₂ hR).trans he,?_,
    fun m hm hn ↦ (hn (standard_interior hq h₁ h₂ hm)).elim⟩
  intro m hm
  simp [Basin.outer] at hm
  have hl := hr.third hc hy hd hR hh.high₁ hh.high₂ hh.different hh.left hh.right
    hm.2 hm.1 (by rwa [← mul_assoc])
  have hs := third_cost hR (mul_nonneg (zero_le_two.trans (wallRate_large T).le) hu.le)
    ht.time ht.cap (ht.after _) (ht.before _) hl
  rw [← mul_assoc] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hu.le)

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
