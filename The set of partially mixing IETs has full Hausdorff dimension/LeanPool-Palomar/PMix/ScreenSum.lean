module

public import PMix.ScreenOne

/-! # Summing the strip identities over a mesh -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Reversal.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}

namespace Screen
variable {g : Plane → ℝ}


theorem add_cover (u : U.states ω) (N : ℕ) (L : ProbabilityMeasure Picture)
    (hm : Measurable g) (hg : ∀ p, |g p| ≤ 1)
    (h : ∀ i ∈ book u N, (∫ z, weight u N i z.1 * g z.2 ∂(L : Measure Picture)) = 0) :
    (∫ z, cover u N z.1 * g z.2 ∂(L : Measure Picture)) = 0 := by
  have hi (i : Patch n) : Integrable (fun z : Picture ↦ weight u N i z.1 * g z.2)
      (L : Measure Picture) := by
    refine Integrable.of_bound ((((weight_mask u N i).meas.comp measurable_fst).mul
      (hm.comp measurable_snd)).aestronglyMeasurable) 1 (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans ((weight_mask _ _ _).bound _)
  simp only [cover,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  exact Finset.sum_eq_zero h

theorem sum_zero (v : A.SpectralView A.chain.channels u L b k π)
    (he : a' < A.chain.clock s' i) (hr : a+1 < A.chain.clock s M) (N : ℕ) :
    (∫ z, cover u N z.1 * gapTest ((U.stage ω s').floorSet i a')
      ((U.stage ω s).floorSet M a) ((U.stage ω s).floorSet M (a+1)) z.2
        ∂(L : Measure Picture)) = 0 := by
  have hm := mgapTest ((U.stage ω s').floor_meas he)
    ((U.stage ω s).floor_meas (Nat.lt_of_succ_lt hr)) ((U.stage ω s).floor_meas hr)
  apply add_cover u N L hm (gap_bound _ _ _)
  intro y hy
  have hh := book_mem.mp hy
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    intro h
    rw [h,zero_mul] at hh
    exact Nat.not_lt_zero _ hh.1))
  exact A.tinted_zero v he hr (show 0 ≤ lo N y.2 by unfold lo; positivity)
    (show lo N y.2 < hi N y.2 by unfold lo hi; exact div_lt_div_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hN) hh.2 y.1.2 N

end Screen
end Admitted
end PMix.Reversal.Atlas
