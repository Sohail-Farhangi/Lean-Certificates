module

public import PCoeff.FlintVisit
public import PCoeff.FlintChoose

/-! # Wide powers exclude a signed period at the selected cut -/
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


open RankBand.Harbor

theorem unsigned (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hu : Gently T.toChanneled u)
    (hb : ∀ s t : ℝ, |s| * t < a → Peak.Channeled.Spot.bill T.toChanneled s t u <
      (1/2)*(Speed.length T.L)⁻¹) (ha : a ∈ Ioc (0:ℝ) (1/2))
    (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z) (hf : Wins H u x z f)
    (hv' : (widthMap H x,z) ∉ visitors T.row T.L T.R u)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hn : Walk q N T.row) (hv : Widths N y b') (heq : M++N = spell H)
    (ho : Flint.Opened (|T.row.jump (widthMap H x) ⬝ᵥ f|/a)
      (Traverse.missed T.row (widthMap H x) f) y (height q (undo M z))) :
    ¬ Flint.Signed q (undo M f) := by
  intro hs
  obtain ⟨i,hi⟩ := ho
  let d := |T.row.jump (widthMap H x) ⬝ᵥ f|
  have hh := he.ahead h i
  have h₀ : 0 ≤ Traverse.missed T.row (widthMap H x) f := measureReal_nonneg
  have h₁ : d/a < y i := sub_pos.mp (pos_of_mul_pos_right (h₀.trans_lt hi) hh.le)
  have hl : d < a * y i := (div_lt_iff₀' ha.1).mp h₁
  have h₂ : d ≤ d/a := (le_div_iff₀ ha.1).mpr
    (mul_le_of_le_one_right (abs_nonneg _) (by linarith [ha.2]))
  have hz := source_base T.cut T.standard he.tall
  have hx' := slice_normal T.cut he.wide
  rw [Traverse.missed_eq T.standard.1 hx'.1 rfl] at hi
  have hm := Flint.lock h T.standard.1 hw hx'
    (fun j ↦ (height_le hz.1 j).trans_eq hz.2) hh.le
    (hi.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ _) hh.le)) hs
  have hl' := hl.trans_le (mul_le_mul_of_nonneg_right ha.2 ((h.width_iff.mp hw).1 i).le)
  have hf' := power_wins (C:=T.toChanneled) hr he.tall hf h hw hn hv heq hm
    (by change 2*d < _; linarith only [hl'])
  exact hv' (admit_small hk ht hr hu hb hx he hf'
    (power_small (C:=T.toChanneled) hx he.tall h hw hm ha.1 hl))

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
