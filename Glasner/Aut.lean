module
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Algebra.Group.Basic

/-! Equip the homeomorphism group with the topology of forward-inverse
pairs. It embeds as a closed subspace because composition is continuous. -/
@[expose] public section
noncomputable section
namespace Katznelson.Glasner
open Topology TopologicalSpace Set

variable {X : Type} [TopologicalSpace X]

def graph (h : X ≃ₜ X) : C(X,X) × C(X,X) :=
  (⟨h,h.continuous⟩,⟨h.symm,h.symm.continuous⟩)

scoped instance autTopology : TopologicalSpace (X ≃ₜ X) :=
  TopologicalSpace.induced graph inferInstance

theorem graph_emb : IsEmbedding (graph (X := X)) :=
  ⟨⟨rfl⟩,fun _ _ h => Homeomorph.ext fun x => congrArg (fun p : C(X,X) × C(X,X) => p.1 x) h⟩

theorem continuous_graph : Continuous (graph (X := X)) := graph_emb.continuous

variable [CompactSpace X]

scoped instance aut_group [T2Space X] : IsTopologicalGroup (X ≃ₜ X) where
  continuous_mul := by
    apply graph_emb.continuous_iff.mpr
    have hf := continuous_graph (X := X)
    exact ((hf.fst.comp continuous_fst).compCM (hf.fst.comp continuous_snd)).prodMk
      ((hf.snd.comp continuous_snd).compCM (hf.snd.comp continuous_fst))
  continuous_inv := graph_emb.continuous_iff.mpr (continuous_graph.snd.prodMk continuous_graph.fst)

theorem eval_cont [T2Space X] : Continuous (fun p : (X ≃ₜ X) × X => p.1 p.2) :=
  (continuous_graph.fst.comp continuous_fst).eval continuous_snd

theorem graph_closed [T2Space X] : IsClosedEmbedding (graph (X := X)) := by
  let Y := C(X,X) × C(X,X)
  let s := {p : Y | p.1.comp p.2 = ContinuousMap.id X ∧ p.2.comp p.1 = ContinuousMap.id X}
  have he : range (graph (X := X)) = s := by
    ext p
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨ContinuousMap.ext h.apply_symm_apply,ContinuousMap.ext h.symm_apply_apply⟩
    rintro ⟨h₁,h₂⟩
    let h : X ≃ₜ X := {
      toFun := p.1
      invFun := p.2
      left_inv := fun x => congrArg (fun f : C(X,X) => f x) h₂
      right_inv := fun x => congrArg (fun f : C(X,X) => f x) h₁
      continuous_toFun := p.1.continuous
      continuous_invFun := p.2.continuous }
    exact ⟨h,rfl⟩
  refine ⟨graph_emb,?_⟩
  rw [he]
  exact (isClosed_eq (continuous_fst.compCM continuous_snd) continuous_const).inter
    (isClosed_eq (continuous_snd.compCM continuous_fst) continuous_const)

theorem aut_complete [MetrizableSpace X] : IsCompletelyMetrizableSpace (X ≃ₜ X) := by
  let := metrizableSpaceMetric X
  exact graph_closed.IsCompletelyMetrizableSpace

end Katznelson.Glasner
end
