module
public import Revision.XVPhase

/-! Obtain all phase limits by refining a nonzero filter. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [Right G]
    {g : R} {u : Filter ℤ}

omit [T2Space G] [Right G] in
theorem refine_limits [u.NeBot] (a : G) :
    ∃ v : Filter ℤ, v.NeBot ∧ v ≤ u ∧ ∃ z, Limits v a z := by
  obtain ⟨v,hv⟩ := Ultrafilter.exists_le u
  have h (q : R) : ∃ c : G, Tendsto (fun n => a ^ value q n) v (𝓝 c) := by
    obtain ⟨c,_,hc⟩ := isCompact_univ.ultrafilter_le_nhds
      (v.map fun n => a ^ value q n) (by simp)
    exact ⟨c,hc⟩
  choose z hz using h
  exact ⟨v,inferInstance,hv,z,hz⟩

theorem Good.mono {v : Filter ℤ} (h : Good g u) (hv : v ≤ u) : Good g v :=
  fun q hq m hm => (h q hq m hm).filter_mono hv


end Katznelson.Layers
end
