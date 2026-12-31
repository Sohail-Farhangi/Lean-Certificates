module

public import PCoeff.PlumeLift

/-! # Recovering the diagonal entries of a transformed measurement -/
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

theorem atom (t : ℝ) (m : Fin k) :
    P.rise t (Pi.single m 1) = P.vertical t m • Pi.single m 1 := by
  ext l
  rw [rise_at,Pi.smul_apply,smul_eq_mul]
  by_cases h : l = m
  · subst l; rfl
  simp [h]

theorem pivot_column (t : ℝ) :
    P.lift t (Pi.single P.pivot 1) = (-t) • Pi.single P.pivot 1 := by
  rw [lift,LinearMap.comp_apply,atom,map_smul,vertical,ite_eq_left (Or.inr rfl)]
  ext m
  rw [Pi.smul_apply,smul_eq_mul,reflect_at,Pi.smul_apply,smul_eq_mul]
  by_cases h : m = P.pivot
  · subst m; simp [P.gather_one]
  simp [h]

theorem clear_column (hd : D (Pi.single P.pivot 1) = 0)
    (he : D (Pi.single m 1) = 1) (t : ℝ) :
    D (P.lift t (Pi.single m 1)) = P.vertical t m := by
  let v := P.rise t (Pi.single m 1)
  change D (v - (gather P.rare v + v P.pivot) • Pi.single P.pivot 1) = _
  rw [map_sub,map_smul,hd,smul_zero,sub_zero,show v = _ from P.atom t m,
    map_smul,he,smul_eq_mul,mul_one]

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
