module

public import Sharp.BooleanBlocks
public import Sharp.Parameters
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Finite Walsh probability laws -/

@[expose] public section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ENNReal
variable {X : Type} [MeasurableSpace X] [Fintype X]

def flatLaw (X : Type) [MeasurableSpace X] [Fintype X] : Measure X :=
  (Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count

instance flatLaw_prob [Nonempty X] : IsProbabilityMeasure (flatLaw X) := by
  have h : (Fintype.card X : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  simp [flatLaw, Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENNReal.inv_mul_cancel h (ENNReal.natCast_ne_top _)]

theorem flatLaw_integral [MeasurableSingletonClass X] (f : X → ℝ) :
    ∫ x, f x ∂flatLaw X = (∑ x, f x) / Fintype.card X := by
  simp [flatLaw, integral_smul_measure, integral_count, div_eq_mul_inv, mul_comm]

variable {n : ℕ}
theorem wal_single (x : Cube n) (j : Fin n) : wal x (Pi.single j 1) = sgn (x j) := by
  unfold wal
  rw [prod_eq_single j]
  · simp
  · intro i _ h
    simp [h]
  · simp

theorem degree_one_sum (x : Cube n) : (∑ j, sgn (x j)) = n - 2*(wt x:ℝ) := by
  have e (j : Fin n) : sgn (x j) = 1 - (if x j ≠ 0 then 2 else 0) := by
    rcases cases_bit (x j) with h|h <;> norm_num [h]
  simp only [e,sum_sub_distrib,← sum_filter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,wt]
  ring

def degreeLaw (b : Block) : Measure (Cube b.n) :=
  (flatLaw (Fin b.n)).map (fun j => Pi.single j 1)

instance degreeLaw_prob (b : Block) : IsProbabilityMeasure (degreeLaw b) := by
  let : Nonempty (Fin b.n) := ⟨⟨0,b.dim⟩⟩
  unfold degreeLaw
  constructor
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem degree_one (b : Block) (x : Cube b.n) (hx : wt x = b.d) :
    (∫ y, wal x y ∂degreeLaw b) = -alpha b.p := by
  have hn : (b.n:ℝ) ≠ 0 := by exact_mod_cast b.dim.ne'
  have hp := b.pos
  rw [degreeLaw,integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable,flatLaw_integral]
  simp only [wal_single,degree_one_sum,hx,b.dist,Fintype.card_fin,alpha]
  field_simp
  ring

end Sharp
