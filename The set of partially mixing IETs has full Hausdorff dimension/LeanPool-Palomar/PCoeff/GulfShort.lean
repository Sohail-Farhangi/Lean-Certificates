module

public import PCoeff.RillAbove

/-! # A comparison at one suspension yields a uniform shortness test -/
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
namespace Gulf
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper


def depth (T : Shining π) := ((Speed.length T.L)⁻¹)^3

theorem depth_pos (T : Shining π) : 0 < depth T := pow_pos (fee_pos T.cut) _

theorem time_ratio (hz : z ∈ source T.row T.L) (hy : y ∈ source T.row T.L)
    (hf : 0 < Edge.value T.row x z f s) :
    (Speed.length T.L)⁻¹ * (height T.row y ⬝ᵥ f) ≤ height T.row z ⬝ᵥ f := by
  obtain ⟨_,h⟩ := good_nonempty hf
  obtain ⟨U,_,_,he⟩ := h.2.2
  rw [← roof_eq T.standard.1 he y,← roof_eq T.standard.1 he z]
  have hh := source_base T.cut T.standard hy
  rw [dotProduct,dotProduct,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  obtain ⟨n,hn⟩ := natural_vector U i
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ vector U i by rw [← hn]; positivity)
  exact (mul_le_of_le_one_right (fee_pos T.cut).le
    ((height_le hh.1 i).trans_eq hh.2)).trans (source_floor T.cut T.standard hz i)

theorem short (hx : x ∈ slice T.R) (hz : z ∈ source T.row T.L)
    (hf : Above T.row (widthMap H x) z f (1-u)) (hu : u < 1)
    (ht : height T.row z ⬝ᵥ f < depth T * den H x) : Short H f := by
  have h₀ := fee_pos T.cut
  have h₁ := h₀.trans_le (area_normal T.cut T.standard (width_apply T.cut H hx).1 hz).1
  intro y hy i
  have h₂ := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (den_le T.cut H hx) h₀.le).trans
      (dual_floor T.cut T.standard H hy)) h₀.le).trans (boost_min T.cut T.standard hy H i)
  apply lt_of_mul_lt_mul_left _ h₀.le
  refine (time_ratio hz hy ((mul_pos (sub_pos.mpr hu) h₁).trans_le hf.2)).trans_lt
    (ht.trans_le ?_)
  unfold depth
  linarith only [mul_le_mul_of_nonneg_left h₂ h₀.le]

end Gulf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
