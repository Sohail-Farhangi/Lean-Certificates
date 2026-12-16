module
public import Katznelson.GateRule
public import Katznelson.ReadTriggers
public import Katznelson.Odometer

/-! A single compact limit, followed by one minimal subsystem. All eventual closed constraints are imposed on this same subsystem. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {Y : Type} [TopologicalSpace Y] (T : System Y) (u : ℕ → Y)

def beyond (n : ℕ) := {x | ∃ m ≥ n, ∃ a, x = T a (u m)}
def limit := ⋂ n, closure (beyond T u n)

theorem limit_invariant : T.Invariant (limit T u) := by
  intro i x hx
  refine mem_iInter.mpr fun n => ?_
  have h : MapsTo (T i) (beyond T u n) (beyond T u n) := by
    rintro _ ⟨m,hm,a,rfl⟩
    exact ⟨m,hm,i+a,(T.add i a _).symm⟩
  exact h.closure (T.cont i) (mem_iInter.mp hx n)

theorem limit_ne [CompactSpace Y] : (limit T u).Nonempty := by
  apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
  · intro i j
    refine ⟨max i j,closure_mono ?_,closure_mono ?_⟩
    · rintro x ⟨m,hm,h⟩
      exact ⟨m,le_trans (le_max_left ..) hm,h⟩
    rintro x ⟨m,hm,h⟩
    exact ⟨m,le_trans (le_max_right ..) hm,h⟩
  · exact fun i => ⟨_,subset_closure ⟨i,le_rfl,0,rfl⟩⟩
  · exact fun _ => isClosed_closure.isCompact
  · exact fun _ => isClosed_closure

structure Core where
  space : Set Y
  sub : space ⊆ limit T u
  closed : IsClosed space
  ne : space.Nonempty
  invariant : T.Invariant space
  minimal : (T.Restricted space invariant).Minimal

theorem core_exists [CompactSpace Y] : Nonempty (Core T u) := by
  obtain ⟨B,hs,hn,hc,hi,hm⟩ := System.min_inside (limit_ne T u)
    (isClosed_iInter (fun _ => isClosed_closure)) (limit_invariant T u)
  exact ⟨⟨B,hs,hc,hn,hi,hm⟩⟩

end Katznelson.Limit
end
