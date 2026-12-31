module

public import PCoeff.PlumePlan
public import PCoeff.PlumeGather

/-! # Independent scales for widths and signed coordinates -/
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

namespace Plume
open Cavity
variable {D : ProbeSpace k}

namespace Plan
variable (P : Plan k)

def horizontal (a t : ℝ) (m : Fin k) :=
  if m = P.win then 2 else if m ∈ P.rare then a*t else a

def vertical (t : ℝ) (m : Fin k) :=
  if m ∈ P.rest ∨ m = P.pivot then t else 1

def expand (a t : ℝ) := Matrix.toLin' (Matrix.diagonal (P.horizontal a t))

def rise (t : ℝ) := Matrix.toLin' (Matrix.diagonal (P.vertical t))

def lift (t : ℝ) := (reflect P.pivot (gather P.rare)).comp (P.rise t)

def chart (a t : ℝ) := (P.expand a t).prodMap (P.lift t)

theorem expand_at (a t : ℝ) (x : Fin k → ℝ) (m : Fin k) :
    P.expand a t x m = P.horizontal a t m * x m := by
  rw [expand,Matrix.toLin'_apply,Matrix.mulVec_diagonal]

theorem rise_at (t : ℝ) (z : Fin k → ℝ) (m : Fin k) :
    P.rise t z m = P.vertical t m * z m := by
  rw [rise,Matrix.toLin'_apply,Matrix.mulVec_diagonal]

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
