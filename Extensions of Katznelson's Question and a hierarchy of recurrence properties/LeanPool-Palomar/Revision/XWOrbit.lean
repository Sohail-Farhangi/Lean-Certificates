module
public import Revision.XWDichotomy
public import Katznelson.Minimal
public import Katznelson.Empirical

/-! Compact orbit closure of an arbitrary torus sequence. We use a transitive system, not a minimal model. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory

variable {X : Type} [TopologicalSpace X]
def shell (T : System X) (x : X) := closure (Set.range (fun i => T i x))

theorem shell_inv (T : System X) (x : X) : T.Invariant (shell T x) := by
  intro i
  apply Set.MapsTo.closure _ (T.cont i)
  rintro _ ⟨n,rfl⟩
  exact ⟨i+n,T.add ..⟩

theorem start (T : System X) (x : X) : x ∈ shell T x :=
  subset_closure ⟨0,T.zero x⟩

theorem realize [CompactSpace X] [MetrizableSpace X] (v : ℤ → X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (T : System Y) (x : Y) (p : C(Y,X)),
      DenseRange (fun n => T n x) ∧ ∀ n, p (T n x) = v n := by
  let S := System.shift X
  let Y := shell S v
  have hc : IsClosed Y := isClosed_closure
  let T := S.Restricted Y (shell_inv S v)
  let x : Y := ⟨v,start S v⟩
  refine ⟨Y,inferInstance,isCompact_iff_compactSpace.mp hc.isCompact,inferInstance,T,x,
    ⟨fun y => y.val 0,(continuous_apply _).comp continuous_subtype_val⟩,?_,fun n => ?_⟩
  · intro y
    apply mem_closure_iff.mpr
    intro U hu hy
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨_,hv,n,rfl⟩ := mem_closure_iff.mp y.property V hV hy
    exact ⟨T n x,hv,n,rfl⟩
  change v (0+n) = v n
  rw [zero_add]


end Katznelson.Lifting.Averaging.Phase
end
