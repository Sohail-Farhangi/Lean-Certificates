module

public import PCoeff.MeshLimits

/-! # Horizontal inequalities under inflation -/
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


def rim (i j w : Fin k) (a u : ℝ) (x : Fin k → ℝ) :=
  (∀ m, 0 < x m) ∧ x w ∈ Ioc (1:ℝ) 2 ∧ x j ≤ 4*u ∧ x i ∈ Ioc a (2*a) ∧
    2*x i < x w

def flat (i j w : Fin k) (x : Fin k → ℝ) :=
  (∀ m, 0 < x m) ∧ 2*x w ∈ Ioc (1:ℝ) 2 ∧ x j ≤ 4 ∧ x i ∈ Ioc (1:ℝ) 2

theorem rim_iff (L : Fan p i j w) (ha : 0 < a) (hb : a < 1/4) (hu : 0 < u) :
    rim i j w a u (stretch j w a u x) ↔ flat i j w x := by
  have hm (m) : 0 < ratios j w a u m := by unfold ratios; split_ifs <;> positivity
  have hx : (∀ m, 0 < stretch j w a u x m) ↔ ∀ m, 0 < x m := by
    simp only [stretch_at,mul_pos_iff_of_pos_left (hm _)]
  have hw : stretch j w a u x w = 2*x w := by simp [stretch_at,ratios]
  have hj : stretch j w a u x j = u*x j := by simp [stretch_at,ratios,L.apart.2.symm]
  have he (m) (h : m ≠ j) (h' : m ≠ w) : stretch j w a u x m = a*x m :=
    by simp [stretch_at,ratios,h,h']
  have hi : a*x i ∈ Ioc a (2*a) ↔ x i ∈ Ioc (1:ℝ) 2 := by
    rw [mem_Ioc,mem_Ioc,mul_comm 2,mul_le_mul_iff_right₀ ha,lt_mul_iff_one_lt_right ha]
  rw [rim,flat,hx,hw,hj,he i L.apart.1 L.ne,hi,mul_comm 4,mul_le_mul_iff_right₀ hu]
  refine and_congr_right fun _ ↦ and_congr_right fun hw' ↦ and_congr_right fun _ ↦ ?_
  refine and_iff_left_of_imp fun hi' ↦ ?_
  linarith only [mul_le_mul_of_nonneg_left hi'.2 ha.le,hb,hw'.1]

end Strand

end Hinge

end Prism
end PMix.Fixed
