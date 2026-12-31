module

public import PCoeff.PierSingle

/-! # Extracting the pole irrespective of its period product -/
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
namespace Pier
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

theorem extract (hr : Solitary T.row)
    (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z)
    (hu : 0 ≤ u) (hf : Wins H u x z f)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hd : d = |T.row.jump (widthMap H x) ⬝ᵥ f|) (hp : 0 < d) (hd' : R*d ≤ T.eps)
    (ht : 0 ≤ height T.row z ⬝ᵥ f) (ht' : (height T.row z ⬝ᵥ f)*d ≤ R)
    (hR : 1 ≤ R) (hh : 1 ≤ R * (height q (undo M z) i*d))
    (hl : missed T.row (widthMap H x) f < height q (undo M z) i * (y i-3*d))
    (hg : |q.jump y i| + d ≤ y i) :
    Wins H (fare R*u) x z (pole M i) ∧ 0 < |q.jump y i| ∧ |q.jump y i| ≤ R*d := by

  have h₀ := zero_lt_one.trans_le hR
  have hz := source_base T.cut T.standard he.tall
  have h₁ (j) := (height_le hz.1 j).trans_eq hz.2
  have h₂ := he.ahead h
  have hx' := slice_normal T.cut he.wide
  have hi : 3*d < y i := sub_pos.mp (pos_of_mul_pos_right
    (measureReal_nonneg.trans_lt hl) (h₂ i).le)
  have h₃ := hl.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (show d ≤ 3*d by linarith only [hp]) _) (h₂ i).le)

  obtain ⟨N,hN₁,hN₂,hN₃⟩ := extend hx he.tall hf.1 h hw
    (Flint.time h T.standard.1 hw hx' h₁ h₂ hd.ge h₃)
  have h₄ := after_tower T.cut T.standard h he.tall i he.wide hw
  have h₅ : |q.jump y i| * height q (undo M z) i ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hg,hp]) (h₂ i).le).trans h₄
  have h₆ : d * height q (undo M z) i ≤ (height T.row z ⬝ᵥ f)*|q.jump y i| := by
    rw [hd,missed_eq T.standard.1 hx'.1 rfl] at hl
    rw [hd]
    exact drift_lower h T.standard.1 hw hx' h₁ h₂ rfl hl
  obtain ⟨hb,hN,hf',hg'⟩ := span_bounds h₀ hp (abs_nonneg _) hh ht' h₆ h₅
  have hwin := any_win hr he hf h hw hN₁ hN₂ hN₃ hu (by linarith only [hi,hp])
    hd hp ((le_mul_of_one_le_left hp.le hR).trans hd') ht h₃ hg (hg'.trans hd') hb hN
  have hg₀ := pos_of_mul_pos_left ((floorAt_pos h₀).trans hf') (h₂ i).le
  exact ⟨hwin,hg₀,hg'⟩

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
