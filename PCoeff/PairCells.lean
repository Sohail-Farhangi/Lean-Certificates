module

public import PCoeff.GoodCenters
public import PCoeff.Law

/-! # Close pairs through a finite coding partition -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Correlation
open Real Metric
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {s : Set E} {d t C r : ℝ}

open Radial
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Law ι} {x : ι → E} {b : ℝ}


def test (x : ι → E) (b : ℝ) (i j : ι) : ℝ := if dist (x i) (x j) ≤ b then 1 else 0

def count (P : Law ι) (x : ι → E) (b : ℝ) := P.avg fun i ↦ P.avg (test x b i)

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem test_mem (x : ι → E) (b : ℝ) (i j : ι) : test x b i j ∈ Icc (0:ℝ) 1 := by
  unfold test
  split <;> simp

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem test_symm (x : ι → E) (b : ℝ) (i j : ι) : test x b i j = test x b j i := by
  unfold test
  rw [dist_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {X : Ω → E}

def cells (X : Ω → E) (r : ℝ) (A B : Set Ω) :=
  {p : Ω × Ω | p.1 ∈ A ∧ p.2 ∈ B ∧ dist (X p.2) (X p.1) < r}

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem cell_bound (A : ι → Set Ω) (hC : 0 ≤ C) (h : ∀ i, ν.real (A i) ≤ C*P.w i)
    (sep : ∀ i j, ∀ u ∈ A i, ∀ v ∈ A j, dist (X v) (X u) < r → dist (x i) (x j) ≤ b)
    (i j : ι) :
    (ν.prod ν).real (cells X r (A i) (A j)) ≤ C^2*(P.w i * (P.w j * test x b i j)) := by
  unfold test
  split
  · refine (measureReal_mono (show cells X r (A i) (A j) ⊆ A i ×ˢ A j from
      fun _ hu ↦ ⟨hu.1,hu.2.1⟩)).trans ?_
    rw [measureReal_prod_prod]
    exact (mul_le_mul (h i) (h j) measureReal_nonneg (mul_nonneg hC (P.nn _))).trans_eq (by ring)
  · rename_i hh
    have he : cells X r (A i) (A j) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun _ hu ↦ hh (sep i j _ hu.1 _ hu.2.1 hu.2.2)
    simp [he]

end Correlation

end PMix.Fixed
