module

public import PCoeff.Independent

/-! # Exchanging the futures preserves product law -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Radial
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Law ι} {L : ℝ}

namespace Independent
variable [DecidableEq ι] {σ : ι → Type*} [∀ i, Fintype (σ i)] (R : ∀ i, Law (σ i))


variable (s : Finset ι)

theorem invariant (x y : ∀ i, σ i) :
    (law R).w (retain s x y) * (law R).w (retain s y x) = (law R).w x * (law R).w y := by
  simp only [law,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s <;> simp [retain,hi,mul_comm]

theorem stable (f : (∀ i, σ i) → ℝ) :
    (law R).avg f = (law R).avg fun x ↦ (law R).avg fun y ↦ f (retain s x y) := by
  let g := fun z : (∀ i, σ i) × (∀ i, σ i) ↦ (law R).w z.1 * (law R).w z.2 * f z.1
  have he := Equiv.sum_comp (exchange (σ:=σ) s) g
  simp only [Fintype.sum_prod_type,g,exchange,Equiv.coe_fn_mk,invariant] at he
  simp only [Law.avg,Finset.mul_sum,← mul_assoc]
  rw [he]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_mul,← Finset.mul_sum,Law.one,mul_one]

def cut : Cut (law R) where
  put := retain s
  stable := stable R s
  forget := forget s

end Independent

end Radial

end PMix.Fixed
