module

public import PCoeff.GateFull

/-! # A larger separation scale at a regular site -/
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


def width (u : ℝ) := u / Hinge.size u

def Roomy (p : Rows (Fin k)) (w : Fin k) (N₀ : ℕ) (u : ℝ) (x : Space k) :=
  (∀ m, width u*x w < x m) ∧ Uncrowded p x (width u*x w) ∧
    ∀ m, m ≠ w → Hinge.size u ^ N₀ * x m < x w

theorem meas (p : Rows (Fin k)) (w : Fin k) (N₀ : ℕ) (u : ℝ) :
    MeasurableSet {x | Roomy p w N₀ u x} := by
  have hx (m : Fin k) : Measurable (fun x : Space k ↦ x m) := measurable_pi_apply m
  simp only [Roomy,Uncrowded,ofPred_and,ofPred_forall]
  refine (MeasurableSet.iInter fun m ↦ measurableSet_lt (measurable_const.mul (hx w)) (hx m)).inter
    ((MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ ?_).inter
      (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (measurable_const.mul (hx m)) (hx w)))
  exact measurableSet_lt (measurable_const.mul (measurable_const.mul (hx w)))
    (diff p .top i j).continuous_of_finiteDimensional.abs.measurable

theorem scale_iff (hs : 0 < s) :
    Roomy p w N₀ u (s • x) ↔ Roomy p w N₀ u x := by
  simp only [Roomy,Uncrowded,Pi.smul_apply,map_smul,smul_eq_mul,
    mul_left_comm (width u) s,mul_left_comm (k:ℝ) s,mul_left_comm (Hinge.size u ^ N₀) s,
    abs_mul,abs_of_pos hs,mul_lt_mul_iff_right₀ hs]

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
