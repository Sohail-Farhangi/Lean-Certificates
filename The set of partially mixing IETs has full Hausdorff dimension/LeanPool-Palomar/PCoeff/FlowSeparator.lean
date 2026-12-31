module

public import PCoeff.FlowGeneric

/-! # Selecting a separating rear coordinate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open PMix.Fixed.Clock
variable {d : ℝ}

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}

open PMix.Fixed.Order
variable {g : Gaps r A J} {H : Block r A J 1} {i j : Fin k}


variable (hb : Bent r) (hw : Swept r A)
open Traverse
variable {x' y' : Space k} {ε ρ : ℝ} {o : Fin k}


open Sector
include C hs

theorem separator : ∃ z ∈ source r A, Edge.Separated r (height r z) := by
  have hp := inlet_pos C hs
  rw [rays_univ] at hp
  by_contra! ht
  apply hp.ne'
  refine measure_mono_null (t := {x | ¬ Edge.Separated r (height r x)}) ?_
    (ae_iff.mp (Traverse.separated hs.1))
  intro x hx hz
  apply ht _ (inlet_source hx.1)
  intro a b he
  apply hz
  change row r ((total r x)⁻¹ • x) ⬝ᵥ vector a = row r ((total r x)⁻¹ • x) ⬝ᵥ vector b at he
  rw [map_smul,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at he
  exact mul_left_cancel₀ (inv_ne_zero hx.2.1.ne') he

end Return
end PMix.Fixed
