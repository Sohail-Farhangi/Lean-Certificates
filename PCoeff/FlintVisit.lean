module

public import PCoeff.FlintPrimitive
public import PCoeff.FlintSmall
public import PCoeff.FlintAdmit
public import PCoeff.FlintPair

/-! # Two large strips at the same cut force a counted visit -/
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


theorem admit_pair (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hu : Gently T.toChanneled u)
    (hb : ∀ s t : ℝ, |s| * t < a → Peak.Channeled.Spot.bill T.toChanneled s t u <
      (1/2)*(Speed.length T.L)⁻¹) (ha : a ∈ Ioc (0:ℝ) (1/2))
    (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z) (hf : Wins H u x z f)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hn : Walk q N T.row) (hv : Widths N y b') (heq : M++N = spell H)
    (hl : |T.row.jump (widthMap H x) ⬝ᵥ f| < a*y i)
    (hw' : Traverse.missed T.row (widthMap H x) f <
      height q (undo M z) i * (y i - |T.row.jump (widthMap H x) ⬝ᵥ f|))
    (ht' : Traverse.missed T.row (widthMap H x) f <
      (height q (undo M z) j - height T.row z ⬝ᵥ f) * y j) :
    (widthMap H x,z) ∈ visitors T.row T.L T.R u := by
  have hz := source_base T.cut T.standard he.tall
  have hz' (i) := (fee_pos T.cut).trans_le (source_floor T.cut T.standard he.tall i)
  have hx' := slice_normal T.cut he.wide
  let S : Spot T.toChanneled := ⟨_,_,he.wide,he.tall⟩
  have hm := RankBand.Harbor.Flint.paired h T.standard.1 hw hx' hz'
    (fun j ↦ (height_le hz.1 j).trans_eq hz.2) (he.ahead h i).le
    (S.time_pos hu hf.2).1.le hw' ht'
  have hl' := hl.trans_le (mul_le_mul_of_nonneg_right ha.2 ((h.width_iff.mp hw).1 i).le)
  have hf' := power_wins (C:=T.toChanneled) hr he.tall hf h hw hn hv heq hm
    (by linarith only [hl'])
  exact admit_small hk ht hr hu hb hx he hf'
    (power_small (C:=T.toChanneled) hx he.tall h hw hm ha.1 hl)

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
