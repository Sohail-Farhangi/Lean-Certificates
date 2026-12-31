module

public import PCoeff.TwinWidths
public import PCoeff.TwinGeneric

/-! # Exact equality of the entrance and oriented terminal scores -/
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


open Defect.Riding

theorem exact_score {m : Marks (face β p)}
    (h : Walk p l q) (hp : p.Valid) (hf : Start p) (hw : Widths l x X)
    (hr : Room m x (direct β (product ℝ l *ᵥ z)) d g)
    (he : Edge.Separated p (height p (product ℝ l *ᵥ z)))
    (hI : End (face β q) i B C) (hz : 0 ≤ ∑ j, direct β z j) (hx : Independent x)
    (hs : 0 < spanLen C X) (hl : 2*spanLen C X < X i) (hd : spanLen C X ≤ d)
    (ht : ∀ j, 0 < height q z j) :
    Edge.value p x (product ℝ l *ᵥ z) (pole l i) (q.jump X i) =
      Barrier.tableScore (face β q) X (direct β z) i C := by
  have h₀ := separated_face β he
  rw [← direct_mul] at hr h₀
  have hv := transfer (face_walk β h) (face_start β hf) (trace_widths β h hw) hr
    h₀ hI hz (widths_independent h hw hx) hs hl hd (by rw [face_height]; exact ht)
  have hh : pole (trace β l) i = pole l i := by rw [pole,pole,trace_matrix]
  rw [direct_mul,hh,face_cost β hp hw.positive] at hv
  exact hv

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
