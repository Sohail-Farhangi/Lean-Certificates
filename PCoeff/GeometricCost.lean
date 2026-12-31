module

public import PCoeff.Affordable

/-! # Exponential band estimates imply a summable boundary cost -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

variable {ι : Type*} {B A : Language ι} {bad : ∀ j, Set (Word ι (2*j+1))}
namespace Gauge
open Finset
variable (G : Gauge ι) {p : ℝ}


theorem affordable_of_geometric {r c t : ℝ}
    (hr : 0 < r) (hc : 0 < c) (ht : 0 ≤ t) (ht' : t < 1)
    (hl : ∀ n, c * r^n ≤ G.Z B G.b n)
    (hu : ∀ j, G.toll bad G.a j ≤ (1-t)/2 * (c*r) * (r^2*t)^j) :
    G.Affordable B bad := by
  have hd (n : ℕ) : 0 < G.Z B G.b n := (mul_pos hc (pow_pos hr _)).trans_le (hl _)
  refine ⟨hd,?_⟩
  intro N
  have he (j : ℕ) :
      G.toll bad G.a j / G.Z B G.b (2*j+1) ≤ (1-t)/2 * t^j := by
    rw [div_le_iff₀ (hd _)]
    apply (hu j).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (hl _) (by
      have : 0 < 1-t := sub_pos.mpr ht'
      positivity))
    rw [mul_pow,pow_succ r (2*j),pow_mul r 2 j]
    exact le_of_eq (by ring)
  apply (sum_le_sum (s := range N) fun j _ ↦ he j).trans
  rw [← mul_sum]
  have h := geom_sum_mul t N
  have hz := pow_nonneg ht N
  linarith

end Gauge
end Pressure
end PMix.Fixed
