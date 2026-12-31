module

public import PCoeff.BallMass

/-! # Good centers at every sufficiently fine scale -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Correlation
open Real Metric
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {s : Set E} {d t C r : ℝ}


def rate (μ : Measure E) (d : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, collisions μ (exp (-(n:ℝ))) ≤ C*exp (-d*n)

def good (μ : Measure E) (t : ℝ) (N : ℕ) :=
  {x | ∀ n ≥ N, μ (ball x (exp (-(n:ℝ)))) ≤ ENNReal.ofReal (exp (-t*n))}

theorem good_cover (h : rate μ d) (ht : t < d) :
    ∀ᵐ x ∂μ, x ∈ ⋃ N, good μ t N := by
  obtain ⟨C,hC,h⟩ := h
  let A := fun n : ℕ ↦ fat μ (exp (-(n:ℝ))) (exp (-t*n))
  have hs : Summable (fun n : ℕ ↦ C*(exp (t-d))^n) :=
    (summable_geometric_of_lt_one (exp_pos _).le
      (Real.exp_lt_one_iff.mpr (sub_neg.mpr ht))).mul_left _
  have hh : (∑' n, μ (A n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n ↦ ?_)
    refine (fat_bound μ _ (exp_pos _)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (exp_pos _)]
    refine (h n).trans_eq ?_
    rw [mul_assoc,← exp_nat_mul,← exp_add]
    ring_nf
  filter_upwards [ae_eventually_notMem (s := A) hh] with x hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp hx
  exact mem_iUnion.mpr ⟨N,fun n hn ↦ (lt_of_not_ge (hN n hn)).le⟩

theorem good_mass (h : rate μ d) (ht : t < d) (hs : 0 < μ s) :
    ∃ N, 0 < μ (s ∩ good μ t N) := by
  by_contra! hn
  have hh : μ (⋃ N, s ∩ good μ t N) = 0 :=
    measure_iUnion_null (fun n ↦ nonpos_iff_eq_zero.mp (hn n))
  rw [← inter_iUnion] at hh
  exact hs.ne' ((measure_congr (show s =ᵐ[μ] s ∩ ⋃ N, good μ t N from by
    filter_upwards [good_cover h ht] with x hx
    exact propext (and_iff_left hx).symm)).trans hh)

end Correlation

end PMix.Fixed
