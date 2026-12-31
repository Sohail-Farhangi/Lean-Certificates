module

public import PCoeff.TwinModel

/-! # Transporting rational independence to an induced width vector -/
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
open Mosaic Thread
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


theorem widths_independent (h : Walk p l q) (hw : Widths l x X)
    (hx : Independent x) : Independent X := by
  intro v hv hn
  have hu := h.product_isUnit ℝ
  have ht := hx (v ᵥ* (product ℝ l)⁻¹) (((h.lattice.inverse hu) v).mpr hv) (by
    intro hz
    apply hn
    simpa only [hz,zero_vecMul] using (redo_vec v hu).symm)
  rw [dotProduct_comm,(h.width_iff.mp hw).2,dotProduct_mulVec,redo_vec v hu,dotProduct_comm] at ht
  exact ht

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
