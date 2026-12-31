module

public import PCoeff.ShortSchedule
public import PCoeff.DepthScale

/-! # Choosing one loss constant for both directions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Charts
open Site
variable (A : Charts G d) {D : ι → Site α} {l m : List ι} {n : ℕ}

variable {A} {M : ℕ} {W B ε K : ℝ}

variable {S : ℕ → Site α} (R : Schedule A S p ε W B)


structure Allowance (A : Charts G d) (p W B K : ℝ) : Prop where
  big : 1 ≤ K
  first : base A.F p B ≤ K
  last : base A.R p B ≤ K
  weight : exp (p*W) ≤ K

theorem allowance_exists (A : Charts G d) (p W B : ℝ) :
    ∃ K, Allowance A p W B K := by
  refine ⟨max (max 1 (base A.F p B)) (max (base A.R p B) (exp (p*W))), ?_⟩
  exact ⟨le_max_of_le_left (le_max_left _ _),le_max_of_le_left (le_max_right _ _),
    le_max_of_le_right (le_max_left _ _),le_max_of_le_right (le_max_right _ _)⟩

theorem length_double (M n : ℕ) : M * n ≤ 2 * M * n := by
  rw [mul_assoc]
  omega

theorem tail_double (M n : ℕ) :
    (M:ℝ)*n ≤ (((List.finRange (2*M*n)).length - M*n : ℕ) : ℝ) := by
  rw [List.length_finRange,← Nat.cast_mul]
  exact Nat.cast_le.mpr (by rw [mul_assoc]; omega)

def Schedule.plan (R : Schedule A S p ε W B) (hM : Depth A M) (hK : Allowance A p W B K)
    (ht : Tilt G M p) (hn : W < (n:ℝ)/2) :
    Plan A (initial S (2*M*n)) (List.finRange (2*M*n)) (M*n) n W B
      (overhead K (ε*(2*M)) n) p M where
  loss := fun i ↦ R.e i.val
  price := R.shortPrice _
  gap := R.shortGap _
  distinct := List.nodup_finRange _
  stop := by rw [List.length_finRange]; exact length_double M n
  extra := tail_double M n
  long := hM.reach _
  shift := hn
  nn := R.wn
  bn := R.bn
  bounded := fun i ↦ R.lengths i.val
  slow := ht
  time := hM.time
  fastF := hM.fastF
  fastR := hM.fastR
  forward := mul_le_mul hK.first (R.pay M n) (exp_pos _).le (zero_le_one.trans hK.big)
  reverse := mul_le_mul hK.last (R.pay M n) (exp_pos _).le (zero_le_one.trans hK.big)
  charge := by
    rw [mul_comm]
    exact mul_le_mul hK.weight (R.pay M n) (exp_pos _).le (zero_le_one.trans hK.big)

end Charts

end Radial

end PMix.Fixed
