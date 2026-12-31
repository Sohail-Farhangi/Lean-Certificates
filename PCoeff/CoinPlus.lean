module

public import PCoeff.CoinStock

/-! # Finite additivity and nonzero mass of each individual word -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Coin
open PMix.Fixed.Pressure Real
open scoped Classical
variable {ι : Type*} {n m l r N j d : ℕ} {E F U : Set (List ι)} (G : Gauge ι)


theorem add_le (hd : ∀ w, w ∈ E → w ∈ F → False) (he : E ⊆ U) (hf : F ⊆ U) :
    stock G n E + stock G n F ≤ stock G n U := by
  have hp := top_mem G
  unfold stock Gauge.mass
  rw [← (G.sums hp _).tsum_add (G.sums hp _)]
  apply ((G.sums hp _).add (G.sums hp _)).tsum_le_tsum _ (G.sums hp _)
  intro w
  by_cases hw : List.ofFn w ∈ E
  · simp [Gauge.term,pool,hw,he hw,show List.ofFn w ∉ F from hd _ hw]
  by_cases hx : List.ofFn w ∈ F
  · simp [Gauge.term,pool,hw,hx,hf hx]
  rw [show G.term (pool n E) G.b w = 0 from indicator_of_notMem (show w ∉ pool n E from hw) _,
    show G.term (pool n F) G.b w = 0 from indicator_of_notMem (show w ∉ pool n F from hx) _,
    add_zero]
  exact G.term_nn _ _ _

theorem atom (v : List ι) : 0 < stock G v.length {v} := by
  let w := v.get
  have hw : w ∈ pool v.length {v} := List.ofFn_get v
  have h := (G.sums (top_mem G) (pool v.length {v})).le_tsum w (fun _ _ ↦ G.term_nn _ _ _)
  rw [Gauge.term,indicator_of_mem hw] at h
  exact (G.wt_pos _ _).trans_le h

end Coin

end PMix.Fixed
