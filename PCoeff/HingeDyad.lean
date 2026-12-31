module

public import PCoeff.HingeBand

/-! # Disjoint dyadic bands up to the square-root width -/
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

open Radial
variable {u δ : ℝ}


def point (u : ℝ) (n : ℕ) := u * 2^n

theorem point_le (m n : ℕ) (h : m < n) (hu : 0 < u) :
    2 * point u m ≤ point u n := by
  rw [point,point,mul_left_comm,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hu.le

theorem Fan.separate (L : Fan p i j w) (d : ℝ) (hu : 0 < u) {m n : ℕ} (h : m < n) :
    Disjoint (band p i j w (point u m) u d) (band p i j w (point u n) u d) := by
  refine Set.disjoint_left.mpr fun y hy hy' ↦ ?_
  have ht (b) (hh : y ∈ band p i j w b u d) : y.1 i ∈ Ioc b (2*b) := by
    simpa [panes,L.ne,L.apart.1] using
      (show y.1 i ∈ panes i j w b u i from hh.1 i (Set.mem_univ _))
  exact (ht _ hy').1.not_ge ((ht _ hy).2.trans (point_le _ _ h hu))

def count (u : ℝ) := ⌊Real.log (1/u) / 2 / Real.log 2⌋₊

theorem point_range (hu : u ∈ Ioo (0:ℝ) 1) {n : ℕ} (hn : n < count u) :
    u ≤ point u n ∧ 2 * point u n ≤ Real.sqrt u := by
  have hp := hu.1
  refine ⟨le_mul_of_one_le_right hp.le (one_le_pow₀ (by norm_num)),?_⟩
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh := (Nat.cast_le.mpr (show n+1 ≤ count u from hn) :
    ((n+1:ℕ):ℝ) ≤ _).trans (Nat.floor_le
      (by have := Real.log_pos ((one_lt_div hp).mpr hu.2); positivity))
  rw [le_div_iff₀ hl,← Real.log_pow,one_div,Real.log_inv] at hh
  rw [point,mul_left_comm,← pow_succ']
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul hp.ne'
    (by positivity),Real.log_sqrt hp.le]
  linarith

end Hinge

end Prism
end PMix.Fixed
