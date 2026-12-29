module
public import Covers.Fifth
public import Revision.ASpecific

/-! All sufficiently late windows at shift five lie in the new set. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Clock
open Finset Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler ShortCover

open Lifting Lifting.Averaging
variable {X : Set Ω} (C : Record X) (p : C(Spin,Spin)) (M : Margin)

theorem late : ∃ k : ℕ, ∀ i ≥ k, ∀ v ∈ returns C i,
    (5+v).toNat ∈ times C p M ∧ (i:ℤ)+2 ≤ 5+v := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous p.continuous) (M.δ/2) (half_pos M.dpos)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (err_small.eventually (gt_mem_nhds hδ))
  refine ⟨k,fun i hi v hv => ?_⟩
  have hh := hv.1
  refine ⟨⟨by omega,fun x hx => ?_⟩,by omega⟩
  rw [Int.toNat_of_nonneg (by omega)]
  exact h ((hv.2 ⟨x,hx⟩ 5).trans (hk (i+3) (by omega)))

end Katznelson.ZeroCase.Clock
end
