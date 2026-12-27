module
public import Revision.XKZLaw

/-! The symmetric interval is the sum of the two one-sided intervals,
with the duplicated origin subtracted once. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

theorem split_sum (v : ℤ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (2*n+1), v (-(n:ℤ)-1+1+i) =
      (∑ i ∈ Finset.range (n+1), v (i:ℤ)) + (∑ i ∈ Finset.range (n+1), v (-(i:ℤ))) - v 0 := by
  rw [show 2*n+1 = (n+1)+n by omega,Finset.sum_range_add]
  have h : ∑ i ∈ Finset.range (n+1), v (-(n:ℤ)-1+1+i) =
      ∑ i ∈ Finset.range (n+1), v (-(i:ℤ)) := by
    rw [← sum_range_reflect (fun i : ℕ => v (-(i:ℤ))) (n+1)]
    refine sum_congr rfl fun i hi => congrArg v ?_
    have := mem_range.mp hi
    omega
  rw [h,sum_range_succ' (fun i : ℕ => v i)]
  have hh : ∑ i ∈ Finset.range n, v (-(n:ℤ)-1+1+↑(n+1+i)) =
      ∑ i ∈ Finset.range n, v (↑(i+1:ℕ)) := by
    exact sum_congr rfl fun _ _ => congrArg v (by omega)
  rw [hh,Nat.cast_zero]
  ring

theorem combine {a b : ℕ → ℝ} {d : ℝ} (ha : Tendsto a atTop (𝓝 d))
    (hb : Tendsto b atTop (𝓝 d)) (z : ℝ) :
    Tendsto (fun n : ℕ => (a n+b n-z*(1/((n:ℝ)+1))) / (2-1/((n:ℝ)+1))) atTop (𝓝 d) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  have ht := ((ha.add hb).sub (h.const_mul z)).div (tendsto_const_nhds.sub h)
    (by norm_num : (2:ℝ)-0 ≠ 0)
  rwa [show (d+d-z*0)/(2-0)=d by ring] at ht

end Katznelson.Correspondence.Kriz
end
