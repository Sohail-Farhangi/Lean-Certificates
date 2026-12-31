module

public import PCoeff.BasinRows
public import PCoeff.BasinCap
public import PCoeff.BasinSlender

/-! # Height bands force width bounds -/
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


structure Banded (q : Rows (Fin k)) (y v : Space k) (i j : Fin k) (d R : ℝ) : Prop where
  different : i ≠ j
  left : d ≤ y i
  right : d ≤ y j
  lower : ∀ m, 1 ≤ R*(height q v m*d)
  upper : ∀ m, height q v m*d ≤ R

def bandCost (T : Shining π) (R : ℝ) := max R (2*R*wallRate T)

theorem Banded.slender (hR : 0 ≤ R) (hu : 0 ≤ u) (hu' : 2*R*wallRate T*u < 1)
    (hq : q.Valid) (hc : v ∈ cone q) (hz : ∀ m, 0 < height q v m)
    (hy : ∀ m, 0 < y m) (hd : 0 < d) (hA : height q v ⬝ᵥ y ≤ 1)
    (hr : RowCosts q y v d (wallRate T*u)) (hb : Banded q y v i j d R) :
    Slender y v i j d (bandCost T R) u := by
  have h' : R ≤ bandCost T R := le_max_left ..
  refine ⟨hb.different,hb.left,hb.right,fun m ↦ (width_cap hc hy hd.le hA hb.lower hR m).trans
    (mul_le_mul_of_nonneg_right h' hd.le),?_,fun m ↦ (post_cap hq hc hz hd.le hb.upper m).trans h'⟩
  intro m hi hj
  have hn := hr.narrow hc hy hd hR hb.lower hb.different hb.left hb.right hi hj
    (by rwa [← mul_assoc])
  rw [← mul_assoc (2*R)] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hu) hd.le)

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
