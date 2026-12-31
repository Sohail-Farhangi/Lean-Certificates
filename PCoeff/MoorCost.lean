module

public import PCoeff.MoorFits

/-! # Exact cost of shrinking a selected ordinate -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}


def expense (X Y : Space k) := ∏ m, 4*(2*X m*Y m)

theorem expense_update (X Y : Space k) (i : Fin k) (a : ℝ) :
    expense X (Function.update Y i (Y i * a)) = expense X Y * a := by
  have he (m) : 4*(2*X m*Function.update Y i (Y i * a) m) =
      4*(2*X m*Y m) * if m = i then a else 1 := by
    by_cases hm : m = i
    · subst m; rw [Function.update_self,ite_eq_left rfl]; ring
    rw [Function.update_of_ne hm,ite_eq_right hm,mul_one]
  unfold expense
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq']
  simp

theorem upd_pos (hy : ∀ m, 0 < Y m) (i : Fin k) (hk : 0 < K) :
    ∀ m, 0 < Function.update Y i K m := by
  intro m
  by_cases hm : m = i
  · subst m; rwa [Function.update_self]
  rw [Function.update_of_ne hm]
  exact hy m

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
