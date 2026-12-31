module

public import PCoeff.PlumeChart

/-! # Signed-coordinate Jacobian and pivot identity -/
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

theorem pivot_first : P.pivot ≠ P.main ∧ P.pivot ≠ P.win :=
  (P.outer_at _).mp P.pivot_outer

theorem pivot_out : P.pivot ∉ P.rest := by simp [rest,P.mem]

theorem gather_one : gather P.rare (Pi.single P.pivot 1) = 1 := by
  rw [gather_single,ite_eq_left P.mem]

theorem rise_det (t : ℝ) : LinearMap.det (P.rise t) = t^(P.rest.card+1) := by
  have hn : Finset.univ.filter (fun m ↦ m ∈ P.rest ∨ m = P.pivot) =
      insert P.pivot P.rest := by ext; simp [or_comm]
  rw [rise,LinearMap.det_toLin',Matrix.det_diagonal]
  simp only [vertical]
  rw [← Finset.prod_filter,Finset.prod_const,hn,Finset.card_insert_of_notMem P.pivot_out]

theorem lift_sum (t : ℝ) (z : Fin k → ℝ) :
    gather P.rare (P.lift t z) = -(t*z P.pivot) := by
  let D := gather P.rare
  let v := P.rise t z
  change D (v - (D v + v P.pivot) • Pi.single P.pivot 1) = _
  rw [map_sub,map_smul,show D (Pi.single P.pivot 1) = 1 from P.gather_one,smul_eq_mul,
    show v P.pivot = t * z P.pivot by simp [v,rise_at,vertical]]
  ring

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
