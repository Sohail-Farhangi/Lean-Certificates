module

public import PCoeff.SideCost

/-! # Disintegration over the middle letters at the cost of two joins -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Gauge
open Real
open scoped Classical
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}

variable {l : ℕ}


theorem centre_bound (hp : p ∈ Icc G.a G.b) (E : Set (Word ι (m+n+l)))
    (c : Word ι n) :
    (∑' w : Word ι l × Word ι m, G.term E p (triple ι m n l (c,w))) ≤
      G.K^2 * G.wt p c * G.cost (m:=m) (l:=l) E c p := by
  have hs := ((triple ι m n l).summable_iff.mpr (G.sums hp E)).prod_factor c
  change (∑' w, (G.term E p ∘ triple ι m n l) (c,w)) ≤ _
  rw [hs.tsum_prod,cost,← tsum_mul_left]
  apply hs.prod.tsum_le_tsum _ ((G.bill_sum hp E c).mul_left _)
  intro v
  rw [bill,← mul_assoc]
  unfold mass
  rw [← tsum_mul_left]
  exact (hs.prod_factor v).tsum_le_tsum (G.triple_term hp E c v)
    ((G.sums hp (fibre E c v)).mul_left _)

theorem centre_sum (hp : p ∈ Icc G.a G.b) (E : Set (Word ι (m+n+l)))
    (f : Word ι n → ℝ) (hf : Summable fun c ↦ G.wt p c * f c)
    (he : ∀ c, G.cost (m:=m) (l:=l) E c p ≤ f c) :
    G.mass E p ≤ G.K^2 * ∑' c, G.wt p c * f c := by
  have hs := (triple ι m n l).summable_iff.mpr (G.sums hp E)
  rw [mass,← (triple ι m n l).tsum_eq]
  change (∑' w, (G.term E p ∘ triple ι m n l) w) ≤ _
  rw [hs.tsum_prod,← tsum_mul_left]
  apply hs.prod.tsum_le_tsum _ (hf.mul_left _)
  intro c
  refine (G.centre_bound hp E c).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (he c) (mul_nonneg (sq_nonneg _) (G.wt_pos _ _).le)

end Gauge
end Pressure
end PMix.Fixed
