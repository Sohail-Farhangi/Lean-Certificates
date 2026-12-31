module

public import PCoeff.GateCrop
public import PCoeff.DuskGaps

/-! # Linear projections onto the three groups of labels -/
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



def strong (P : Plan k) : Endo k :=
  Matrix.toLin' (diagonal (fun i ↦ if i = P.win then 2 else 0))

def medium (P : Plan k) : Endo k :=
  Matrix.toLin' (diagonal (fun i ↦ if i = P.win then 0 else if i ∈ P.rare then 0 else 1))

def weak (P : Plan k) (K : ℝ) : Endo k :=
  Matrix.toLin' (diagonal (fun i ↦ if i = P.win then 0 else if i ∈ P.rare then K else 0))

theorem compose (hK : 0 < K) (P : Plan k) (x : Fin k → ℝ) :
    (2:ℝ)⁻¹ • strong P x + medium P x + K⁻¹ • weak P K x = x := by
  funext i
  simp only [strong,medium,weak,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.toLin'_apply,
    Matrix.mulVec_diagonal]
  split_ifs <;> simp [hK.ne']

theorem expand_eq (hu : 0 < u) (P : Plan k) (K η : ℝ) (x : Fin k → ℝ) :
    P.expand (Axis.width η u) (Axis.tilt K η u) x =
      strong P x + Axis.width η u • medium P x + u • weak P K x := by
  funext i
  simp only [P.expand_at,Plan.horizontal,strong,medium,weak,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.toLin'_apply,Matrix.mulVec_diagonal,Axis.tilt,
    mul_div_cancel₀ _ (Axis.width_pos η hu).ne']
  split_ifs <;> ring

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
