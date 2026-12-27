module
public import Revision.Convergence
public import Revision.AllMotions
public import Revision.WeakMix

/-! Place returns beyond any lower bound alongside finite rotation tests. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


open Hull Motion
variable {X : Set Ω} (C : Record X)

theorem Record.select (k : ℕ) (α : Fin k → Torus) (i : ℕ) :
    ∃ d ∈ C.D i, k+1 ≤ i → Hits α (err i) d := by
  by_cases hi : k+1 ≤ i
  · cases i with
    | zero => omega
    | succ j =>
      let β (b : Fin (j+1)) := if h : b.val < k then α ⟨b.val,h⟩ else 0
      obtain ⟨_,⟨d,hd,rfl⟩,hu⟩ := Tower.hit_simple (C.hits (j+1)) β
      refine ⟨_,hd,fun _ b => ?_⟩
      simpa [β,b.isLt] using hu ⟨b.val,by omega⟩
  obtain ⟨n,hn⟩ := C.has i
  exact ⟨n,hn,fun h => (hi h).elim⟩

theorem Record.placed [CompactSpace X] : Placed (go C.T 1) := by
  intro U hu hx m k _ ε he α
  choose d hd hh using C.select k α
  have ht := C.powers hd
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := ((ht.eventually (hu.eventually_mem hx)).and
    ((eventually_ge_atTop m).and ((eventually_ge_atTop (k+1)).and
      (err_small.eventually (gt_mem_nhds he))))).exists
  have hp := C.late i _ (hd i)
  exact ⟨d i,⟨h₂.trans hp.le,h₁⟩,by omega,fun j => (hh i h₃ j).trans h₄⟩

end Katznelson.ZeroCase
end
