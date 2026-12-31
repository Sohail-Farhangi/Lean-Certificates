module

public import PCoeff.PairCells

/-! # Finite comparison of the two collision probabilities -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {X : Ω → E}


theorem compare (hX : Measurable X) (A : ι → Set Ω) (hc : ∀ u, ∃ i, u ∈ A i)
    (hC : 0 ≤ C) (h : ∀ i, ν.real (A i) ≤ C*P.w i)
    (sep : ∀ i j, ∀ u ∈ A i, ∀ v ∈ A j, dist (X v) (X u) < r → dist (x i) (x j) ≤ b) :
    collisions (ν.map X) r ≤ C^2 * count P x b := by
  unfold collisions Measure.real
  rw [Measure.map_prod_map ν ν hX hX,Measure.map_apply (hX.prodMap hX) (near_meas r)]
  have hsub : (Prod.map X X) ⁻¹' near E r ⊆ ⋃ i, ⋃ j, cells X r (A i) (A j) := by
    rintro ⟨u,v⟩ huv
    obtain ⟨i,hi⟩ := hc u
    obtain ⟨j,hj⟩ := hc v
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hi,hj,huv⟩⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  unfold count Law.avg
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ (measureReal_iUnion_fintype_le _).trans ?_
  exact Finset.sum_le_sum fun j _ ↦ cell_bound A hC h sep i j

theorem finite_bound (hX : Measurable X) (A : ι → Set Ω) (hc : ∀ u, ∃ i, u ∈ A i)
    (hC : 0 ≤ C) (h : ∀ i, ν.real (A i) ≤ C*P.w i)
    (diam : ∀ i, ∀ u ∈ A i, dist (X u) (x i) ≤ r/2) :
    collisions (ν.map X) r ≤ C^2 * count P x (2*r) := by
  apply compare hX A hc hC h
  intro i j u hu v hv huv
  linarith only [diam i u hu,diam j v hv,huv,dist_comm (x i) (X u),dist_comm (X v) (X u),
    dist_triangle (x i) (X u) (X v), dist_triangle (x i) (X v) (x j)]

end Correlation

end PMix.Fixed
