module

public import PCoeff.IncidenceSieve

/-! # Summing rectangular costs with weighted overlap -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}

variable {P G H : Kernel k} {δ : ℝ}

open Real
variable {T U₀ W : ℝ} {J : ℕ}


theorem sum_cover {ι α Z : Type*} [Fintype ι] [MeasurableSpace Z] (μ : Measure Z)
    (p : ι → ℝ) (v : ι → Finset α) (E : ι → α → Set Z)
    (hp : ∀ i, 0 ≤ p i) (hA : 0 ≤ a) (hB : 0 ≤ b) (hC : 0 ≤ c)
    (hw : ∑ i, p i ≤ U) (hs : (Fintype.card ι:ℝ) ≤ V)
    (hc : ∀ i, ((v i).card:ℝ) ≤ c)
    (he : ∀ i, ∀ y ∈ v i, μ.real (E i y) ≤ p i*a+b) :
    μ.real (⋃ i ∈ (Finset.univ : Finset ι), ⋃ y ∈ v i, E i y) ≤ c * (U*a + V*b) := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine le_trans (b:=∑ i, c * (p i*a+b)) (Finset.sum_le_sum fun i _ ↦ ?_) ?_
  · apply (measureReal_biUnion_finset_le (v i) _).trans
    apply (Finset.sum_le_sum (he i)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc i) (add_nonneg (mul_nonneg (hp i) hA) hB)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hw hA)
    (mul_le_mul_of_nonneg_right hs hB)) hC

end Incidence

end PMix.Fixed
