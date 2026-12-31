module

public import PCoeff.SideCost

/-! # Charging exceptional future words and then exceptional past words -/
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


theorem cost_nn (E : Set (Word ι (m+n+l))) (c : Word ι n) (p : ℝ) :
    0 ≤ G.cost (m:=m) (l:=l) E c p := tsum_nonneg (G.bill_nn _ _ _)

theorem cost_split (h : ∀ j, G.mass (Set.univ : Set (Word ι j)) G.b ≤ 1)
    (E : Set (Word ι (m+n+l))) (c : Word ι n) (F : Set (Word ι l)) {B : ℝ}
    (hB : 0 ≤ B) (he : ∀ v ∉ F, G.mass (fibre (m:=m) E c v) G.b ≤ B) :
    G.cost (m:=m) (l:=l) E c G.b ≤ G.mass F G.b+B := by
  have hp := right_mem_Icc.mpr G.ab.le
  have hf : ∑' v : Word ι l, G.wt G.b v ≤ 1 := by
    simpa only [mass,term,indicator_univ] using h l
  refine le_trans ?_ (add_le_add le_rfl (mul_le_of_le_one_left hB hf))
  unfold mass
  rw [← tsum_mul_right,← (G.sums hp F).tsum_add ((G.all_summable hp l).mul_right B)]
  refine (G.bill_sum hp E c).tsum_le_tsum ?_ ((G.sums hp F).add
    ((G.all_summable hp l).mul_right B))
  intro v
  by_cases hv : v ∈ F
  · rw [term,indicator_of_mem hv]
    exact (mul_le_of_le_one_right (G.wt_pos _ _).le
      ((G.mass_subset hp (Set.subset_univ _)).trans (h m))).trans
      (le_add_of_nonneg_right (mul_nonneg (G.wt_pos _ _).le hB))
  exact (mul_le_mul_of_nonneg_left (he v hv) (G.wt_pos _ _).le).trans
    (le_add_of_nonneg_left (G.term_nn _ _ _))

end Gauge
end Pressure
end PMix.Fixed
