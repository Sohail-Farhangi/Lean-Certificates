module

public import PCoeff.Schedule

/-! # Passing to the first k scheduled positions -/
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


def Schedule.shortGap (k : ℕ) : Gap A (initial S k) W B where
  region := R.gap.region
  inner := R.gap.inner
  inside := R.gap.inside
  step := fun i ↦ R.gap.step i.val
  length := fun i ↦ R.gap.length i.val
  separated := fun i ↦ R.gap.separated i.val

theorem Schedule.shortPrice (k : ℕ) :
    Tariff (initial S k) G p (fun i ↦ R.e i.val) :=
  ⟨R.tariff.bottom,fun i ↦ R.tariff.nn i.val,fun i ↦ R.tariff.price i.val⟩

theorem Schedule.pay (M n : ℕ) :
    exp (∑ i : Fin (2*M*n), R.e i.val) ≤ exp (ε * (2*M) * n) := by
  rw [Fin.sum_univ_eq_sum_range,exp_le_exp]
  refine (R.budget _).trans_eq ?_
  push_cast
  ring

end Charts

end Radial

end PMix.Fixed
