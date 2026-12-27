module
public import Revision.Rigid
public import Revision.Motion

/-! Every selection from the constructed decks converges uniformly forwards and backwards. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


open Hull Motion
variable {X : Set Ω} (C : Record X)

theorem Record.powers [CompactSpace X] {d : ℕ → ℕ} (hd : ∀ i, d i ∈ C.D i) :
    Tendsto (fun i => go C.T 1 ^ d i) atTop (𝓝 (go C.T 1)) := by
  simp only [go_pow]
  rw [emb.tendsto_nhds_iff]
  change Tendsto (fun i => (front (go C.T (d i)),front (go C.T (d i))⁻¹))
    atTop (𝓝 (_, _))
  rw [nhds_prod_eq]
  apply Tendsto.prodMk
  · rw [ContinuousMap.tendsto_iff_tendstoUniformly]
    intro U hU
    obtain ⟨δ,hδ,hm⟩ := entourage C hU
    filter_upwards [err_small.eventually (gt_mem_nhds hδ)] with i hi x
    apply hm
    intro j
    have he := C.coord _ _ (hd i) (C.T 1 x) j
    rw [← C.T.add,sub_add_cancel] at he
    exact (he.trans hi).le
  rw [ContinuousMap.tendsto_iff_tendstoUniformly]
  intro U hU
  obtain ⟨δ,hδ,hm⟩ := entourage C hU
  filter_upwards [err_small.eventually (gt_mem_nhds hδ)] with i hi x
  apply hm
  intro j
  have he := C.coord _ _ (hd i) (C.T (-(d i:ℤ)) x) j
  rw [← C.T.add,show (d i:ℤ)-1 + -(d i:ℤ) = -1 by omega,dist_comm] at he
  exact (he.trans hi).le

end Katznelson.ZeroCase
end
