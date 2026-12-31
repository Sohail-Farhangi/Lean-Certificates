module

public import PCoeff.GateRay

/-! # Coordinates and ordinary widths along a ray -/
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

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}



def edgeX (P : Plan k) (K η : ℝ) (x : Fin k → ℝ) (u : ℝ) :=
  P.expand (Axis.width η u) (Axis.tilt K η u) x

def edgeZ (P : Plan k) (K η : ℝ) (z : Fin k → ℝ) (u : ℝ) :=
  P.lift (Axis.tilt K η u) z

theorem x_win (P : Plan k) (K η u : ℝ) (x : Fin k → ℝ) :
    edgeX P K η x u P.win = 2*x P.win := by
  rw [edgeX,P.expand_at,Plan.horizontal,ite_eq_left rfl]

theorem x_rare (hm : i ∈ P.rare) (hu : 0 < u) :
    edgeX P K η x u i = K*u*x i := by
  have hn : i ≠ P.win := fun h ↦ P.clear (h ▸ hm)
  rw [edgeX,P.expand_at,Plan.horizontal,ite_eq_right hn,ite_eq_left hm,Axis.tilt,
    mul_div_cancel₀ _ (Axis.width_pos η hu).ne']

theorem x_mid (hi : i ≠ P.win) (hm : i ∉ P.rare) :
    edgeX P K η x u i = Axis.width η u*x i := by
  rw [edgeX,P.expand_at,Plan.horizontal,ite_eq_right hi,ite_eq_right hm]

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
