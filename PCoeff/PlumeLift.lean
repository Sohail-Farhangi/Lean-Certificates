module

public import PCoeff.PlumeVertical

/-! # Individual expanded coordinates and the auxiliary sum -/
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

theorem lift_at (t : ℝ) (z : Fin k → ℝ) (hm : m ≠ P.pivot) :
    P.lift t z m = P.vertical t m * z m := by
  rw [lift,LinearMap.comp_apply,reflect_at,ite_eq_right hm,rise_at]

theorem lift_win (t : ℝ) (z : Fin k → ℝ) : P.lift t z P.win = z P.win := by
  rw [lift_at _ _ _ P.pivot_first.2.symm]
  simp [vertical,rest,outer,P.pivot_first.2.symm]

theorem lift_main (t : ℝ) (z : Fin k → ℝ) : P.lift t z P.main = z P.main := by
  rw [lift_at _ _ _ P.pivot_first.1.symm]
  simp [vertical,rest,outer,P.pivot_first.1.symm]

theorem lift_rest (t : ℝ) (z : Fin k → ℝ) (hm : m ∈ P.rest) :
    P.lift t z m = t * z m := by
  have hn : m ≠ P.pivot := fun he ↦ P.pivot_out (he ▸ hm)
  rw [lift_at _ _ _ hn,vertical,ite_eq_left (Or.inl hm)]

theorem lift_aux (t : ℝ) (z : Fin k → ℝ) :
    gather P.rest (P.lift t z) = t * gather P.rest z := by
  rw [gather_at,gather_at,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hm ↦ P.lift_rest t z hm

theorem lift_rare (t : ℝ) (z : Fin k → ℝ) (hm : m ∈ P.rare) (hn : m ≠ P.pivot) :
    P.lift t z m = z m := by
  rw [lift_at _ _ _ hn]
  simp [vertical,rest,hm,hn]

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
