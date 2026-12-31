module

public import PCoeff.AllStops
public import PCoeff.FiveLosses
public import PCoeff.Polynomial

/-! # Coding at a single resolution -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real
variable {C H U K p δ : ℝ}

open Correlation
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {X : Ω → Space d} {s : Set (Space d)} {M n : ℕ}


structure Sample {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (X : Ω → Space d)
    (M n : ℕ) (C H U K p δ : ℝ) where
  ι : Type
  [fin : Fintype ι]
  P : Law ι
  x : ι → Space d
  cells : ι → Set Ω
  cover : ∀ u, ∃ i, u ∈ cells i
  dominates : ∀ i, ν.real (cells i) ≤ overhead K δ n * P.w i
  diameter : ∀ i, ∀ u ∈ cells i, dist (X u) (x i) ≤ exp (-(n:ℝ))/2
  layers : Fin (M*n) → Layer P x C H U (fsize n) (bsize n)
    (prefixCost K δ p n) (overhead K δ n) n
  close : covered layers

attribute [instance] Sample.fin

theorem Sample.estimate (T : Sample ν X M n C H U K p δ) (hX : Measurable X)
    (hd : 1 ≤ d) (hC : 0 < C) (hK : 1 ≤ K) (hδ : 0 ≤ δ) (hn : 1 ≤ n) :
    collisions (ν.map X) (exp (-(n:ℝ))) ≤
      prefactor d M C H U K * n * exp (-floorDim d p δ*n) := by
  have ha := overhead_ge hK hδ n
  have hl : 0 ≤ prefixCost K δ p n := mul_nonneg (zero_le_one.trans ha) (exp_pos _).le
  have he : rad n ≤ bsize n :=
    (rad_exp _).trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
  refine (finite_bound hX T.cells T.cover (zero_le_one.trans ha) T.dominates T.diameter).trans ?_
  exact (mul_le_mul_of_nonneg_left (all_stops T.layers T.close hd hC
    (exp_pos _) (bsize_mem hn) hl ha he) (sq_nonneg _)).trans_eq (combine _ _ _ _ _ _ _ _ _)

end Radial

end PMix.Fixed
