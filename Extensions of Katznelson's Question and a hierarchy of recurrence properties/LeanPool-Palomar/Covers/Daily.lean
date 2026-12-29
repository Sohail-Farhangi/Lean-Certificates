module
public import Covers.MeanGap
public import Covers.Drive
public import Katznelson.SliceBound

/-! Finite equal-weight means and the two orders of averaging. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset

variable {I J : Type} [Fintype I] [Fintype J]
def avg (f : I → ℝ) := (Fintype.card I : ℝ)⁻¹ * ∑ i, f i

theorem avg_const (I : Type) [Fintype I] [Nonempty I] (x : ℝ) :
    avg (fun _ : I => x) = x := by
  rw [avg,Finset.sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem avg_bounds [Nonempty I] {f g : I → ℝ} {e : ℝ} (h : ∀ i, |f i - g i| ≤ e) :
    |avg f - avg g| ≤ e := by
  rw [avg,avg,← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card I:ℝ)⁻¹)]
  calc
    _ ≤ avg (fun _ : I => e) :=
      mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun i _ => h i))) (by positivity)
    _ = e := avg_const _ _

theorem avg_pair (f : I × J → ℝ) : avg f = avg (fun i => avg (fun j => f (i,j))) := by
  simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← mul_sum]
  rw [mul_inv, mul_assoc]

theorem avg_rev (f : I × J → ℝ) : avg f = avg (fun j => avg (fun i => f (i,j))) := by
  rw [avg_pair]
  simp only [avg,← mul_sum]
  rw [sum_comm,mul_left_comm]

theorem avg_tower {m : ℕ} (f : Fin m → ℝ) : avg f = Tower.mean f := by
  simp only [avg,Tower.mean,Fintype.card_fin,← mul_sum,one_div]

theorem avg_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : I → X → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    (∫ x, avg (fun i => f i x) ∂μ) = avg (fun i => ∫ x, f i x ∂μ) := by
  simp only [avg,integral_const_mul,integral_finsetSum _ (fun i _ => hf i)]

end Katznelson.Eleven.Refreshing
end
