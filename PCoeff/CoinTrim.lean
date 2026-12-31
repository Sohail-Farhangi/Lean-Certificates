module

public import PCoeff.CoinUniform
public import PCoeff.Tail

/-! # Removal of the excessively long roof tail -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Coin
open PMix.Fixed.Pressure Real
open scoped Classical
variable {ι : Type*} {n m l r N j d : ℕ} {E F U : Set (List ι)} (G : Gauge ι)

variable (v : List ι)

variable {G} {h H : ℝ} (b : Bulk G h H)
include b


theorem Bulk.trim :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (E : Set (List ι)) (v : List ι), Forces E v →
      ∀ N, ∃ n ≥ N, ε < G.mass (pool n E ∩ G.short G.cap n) G.b := by
  obtain ⟨ε,he,hr⟩ := b.uniform
  have ht : Tendsto (fun n : ℕ ↦ exp (-(n:ℝ))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨ε/2,half_pos he,fun E v hv N ↦ ?_⟩
  obtain ⟨n,hn,hn'⟩ := hr E v hv (max N M)
  obtain ⟨hl,hh⟩ := max_le_iff.mp hn
  have hsub : pool n E ⊆ pool n E ∩ G.short G.cap n ∪ G.long G.cap n :=
    fun w hw ↦ (le_total (G.roof n w) (G.cap*n)).imp (fun h ↦ ⟨hw,h⟩) id
  have hx := (G.mass_subset (top_mem G) hsub).trans ((G.mass_union (top_mem G) _ _).trans
    (add_le_add le_rfl (G.tail (top_mem G) (half_le_self (sub_nonneg.mpr G.ab.le)) n)))
  refine ⟨n,hl,?_⟩
  unfold stock at hn'
  linarith only [hn',hx,hM n hh]

end Coin

end PMix.Fixed
