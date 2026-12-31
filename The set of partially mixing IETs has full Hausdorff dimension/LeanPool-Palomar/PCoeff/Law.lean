module

public import PCoeff.Cone

/-! # Weighted finite averages at a fixed resolution -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}


structure Law (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  nn : ∀ i, 0 ≤ w i
  one : ∑ i, w i = 1

namespace Law
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : Law ι) (Q : Law κ)
variable {f g : ι → ℝ}

def avg (f : ι → ℝ) := ∑ i, P.w i * f i
def prob (U : Set ι) := P.avg (U.indicator fun _ ↦ 1)

theorem mono (h : ∀ i, f i ≤ g i) : P.avg f ≤ P.avg g :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (P.nn i)

@[simp] theorem const (x : ℝ) : P.avg (fun _ ↦ x) = x := by
  rw [avg,← Finset.sum_mul,P.one,one_mul]

theorem upper {x : ℝ} (h : ∀ i, f i ≤ x) : P.avg f ≤ x := (P.mono h).trans_eq (P.const _)
theorem pos (h : ∀ i, 0 ≤ f i) : 0 ≤ P.avg f :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.nn _) (h i)

theorem add (f g : ι → ℝ) : P.avg (fun i ↦ f i + g i) = P.avg f + P.avg g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]
theorem sub (f g : ι → ℝ) : P.avg (fun i ↦ f i - g i) = P.avg f - P.avg g := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib]
theorem left (x : ℝ) (f : ι → ℝ) : P.avg (fun i ↦ x * f i) = x * P.avg f := by
  simp only [avg,Finset.mul_sum,mul_left_comm]
theorem right (x : ℝ) (f : ι → ℝ) : P.avg (fun i ↦ f i * x) = P.avg f * x := by
  simp only [avg,Finset.sum_mul,mul_assoc]
theorem swap (f : ι → κ → ℝ) : P.avg (fun i ↦ Q.avg (f i)) =
    Q.avg (fun j ↦ P.avg fun i ↦ f i j) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

end Law

end Radial

end PMix.Fixed
