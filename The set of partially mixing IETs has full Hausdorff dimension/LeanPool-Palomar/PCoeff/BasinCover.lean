module

public import PCoeff.BasinEnlarge
public import PCoeff.BasinSlender

/-! # The two-wide comparison lies in the finite family of boxes -/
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


theorem Slender.capture (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : Entrance T x z) (hz : z ∈ inlet T.row T.L)
    (hu : Gently T.toChanneled u) (hu' : 0 < u) (hf : Above T.row x z f (1-u))
    (D : Port T.row T.L T.R q) (hg : x ∈ raw (marked T.L T.R D.gap.val))
    (hw : Widths D.start x y) (hs : s = T.row.jump x ⬝ᵥ f) (hd : 0 < |s|)
    (hR : 0 ≤ R) (hK : 2*k*R*u ≤ 1)
    (hh : Slender y (undo D.start z) i j |s| R u) :
    (x,z) ∈ Basin.briefHits T.row T.L T.R (envelope T R) u := by
  obtain ⟨W,hW,hl,hm⟩ := two_broad hk ht hr hx hz hu hu' hf D.left hw hs hd hh.different
    hh.left hh.right (hh.remainder hd.le hR hu'.le hK)
  have hA := (area_normal T.cut T.standard hx.wide hx.tall).1
  have he : height T.row z ⬝ᵥ x = height q (undo D.start z) ⬝ᵥ y := by
    rw [(D.left.width_iff.mp hw).2,transport_area D.left T.standard.1]
  rw [he] at hA
  have hl' : R ≤ envelope T R := le_max_left ..
  refine Basin.brief_capture D hg hw hh.different hW hl ?_ ?_ ?_
  · intro m
    rw [Basin.size]
    split
    next hs' =>
      simp only [Basin.outer,Finset.mem_erase] at hs'
      exact (hh.narrow m hs'.2.1 hs'.1).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right hl' hu'.le) hh.left hd.le (mul_nonneg (hR.trans hl') hu'.le))
    rw [mul_one]
    exact (hh.cap m).trans (mul_le_mul hl' hh.left hd.le (hR.trans hl'))
  · intro m
    simpa using envelope_charge (T:=T) hR (abs_nonneg _) (hh.cap i) zero_le_one
      ((hh.post m).trans (by rw [mul_one]; exact le_max_left ..)) hA
  exact envelope_charge (T:=T) hR (abs_nonneg _) (hh.cap i) hu'.le
    (hm.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hu'.le)) hA

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
