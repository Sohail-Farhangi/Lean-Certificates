module

public import PCoeff.GlowBarred

/-! # Conservation of area supplies the initial tall label -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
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

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Glow
variable {N₀ : ℕ}


theorem conserved (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y) (z : Space k) :
    height q (undo l z) ⬝ᵥ y = height p z ⬝ᵥ x := by
  rw [undo_height h hp,← dotProduct_mulVec,← (h.width_iff.mp hw).2]

theorem tall (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : z ∈ cone p) (hd : 0 ≤ d) (hy : ∀ i, y i ≤ b)
    (hh : k*(2*a*b) < (height p z ⬝ᵥ x)*d) : ∃ i, 2*a < height q (undo l z) i*d := by
  by_contra! hn
  rw [← conserved h hp hw,dotProduct,Finset.sum_mul] at hh
  apply hh.not_ge
  have hc := undo_cone h hp hz
  have ht (i : Fin k) : height q (undo l z) i*y i*d ≤ 2*a*b := by
    rw [mul_right_comm]
    exact mul_le_mul (hn i) (hy i) ((h.width_iff.mp hw).1 i).le
      ((mul_nonneg (height_nn hc i) hd).trans (hn i))
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ ht i))

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
