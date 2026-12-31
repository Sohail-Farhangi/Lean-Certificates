module

public import PCoeff.Gauge

/-! # A minorization bound on a single buffer cylinder -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Rare

theorem buffer_bound {w a b x U V δ D e : ℝ}
    (hw : 0 < w) (hb : δ*V*w ≤ b)
    (ha : |a-U*w| ≤ D*w) (hx : |x*w-a*b| ≤ e*b*w) :
    |x-U*b-δ*V*(a-U*w)| ≤ e*b+D*(b-δ*V*w) := by
  apply le_of_mul_le_mul_right _ hw
  have ht := abs_le.mp hx
  conv_lhs => rhs; rw [← abs_of_pos hw]
  rw [← abs_mul]
  have hh := mul_le_mul_of_nonneg_right (abs_le.mp ha).1 (sub_nonneg.mpr hb)
  apply abs_le.mpr
  constructor <;> linarith only [ht.1,ht.2,hh,
    mul_le_mul_of_nonneg_right (abs_le.mp ha).2 (sub_nonneg.mpr hb)]

theorem sum_error {ι : Type*} {f g : ι → ℝ} {F G : ℝ}
    (hf : HasSum f F) (hg : HasSum g G) (h : ∀ i, |f i| ≤ g i) :
    |F| ≤ G := by
  rw [abs_le]
  exact ⟨hasSum_le (fun i ↦ (abs_le.mp (h i)).1) hg.neg hf,
    hasSum_le (fun i ↦ (abs_le.mp (h i)).2) hf hg⟩

theorem buffer_sum {ι : Type*} {w a b x : ι → ℝ} {U V Z δ D e : ℝ}
    (sw : HasSum w 1) (sa : HasSum a U) (sb : HasSum b V) (sx : HasSum x Z)
    (hw : ∀ i, 0 < w i) (hb : ∀ i, δ*V*w i ≤ b i)
    (ha : ∀ i, |a i-U*w i| ≤ D*w i)
    (hx : ∀ i, |x i*w i-a i*b i| ≤ e*b i*w i) :
    |Z-U*V| ≤ (e+(1-δ)*D)*V := by
  have ht := sum_error
    ((sx.sub (sb.mul_left U)).sub ((sa.sub (sw.mul_left U)).mul_left (δ*V)))
    ((sb.mul_left e).add ((sb.sub (sw.mul_left (δ*V))).mul_left D))
    (fun i ↦ buffer_bound (hw i) (hb i) (ha i) (hx i))
  rw [mul_one,sub_self,mul_zero,sub_zero,mul_one] at ht
  refine ht.trans_eq ?_
  ring

end Rare
end PMix.Fixed
