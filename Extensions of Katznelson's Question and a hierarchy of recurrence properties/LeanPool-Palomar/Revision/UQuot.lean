module
public import Revision.UCover

/-! Finite-dimensional observations of a compact fiber group and their effect on the cocycle. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



open RegisterAction Expressions.Curves

structure Probe (K : Type) [Group K] [TopologicalSpace K] where
  Q : Type
  metric : MetricSpace Q
  group : Group Q
  compact : CompactSpace Q
  top : IsTopologicalGroup Q
  E : Type
  ring : NormedRing E
  alg : NormedAlgebra ℝ E
  fd : FiniteDimensional ℝ E
  model : Model Q E
  q : K →* Q
  cont : Continuous q
  onto : Surjective q

attribute [instance] Probe.metric Probe.group Probe.compact Probe.top
  Probe.ring Probe.alg Probe.fd

variable {K : Type} [Group K] [TopologicalSpace K]

def Probed (K : Type) [Group K] [TopologicalSpace K] : Prop :=
  ∀ V ∈ 𝓝 (1:K), ∃ p : Probe K, ∃ W ∈ 𝓝 (1:p.Q), p.q ⁻¹' W ⊆ V

def Probe.project (p : Probe K) {Z : Process} (α : Cocycle Z K) : Cocycle Z p.Q where
  C t z := p.q (α.C t z)
  meas t U hu := α.meas t _ (hu.preimage p.cont)
  add a b z := by rw [α.add,map_mul]
  rich := by
    intro B D hb hd U hu hn
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,rfl⟩ := p.onto x
    exact α.rich B D hb hd _ (hu.preimage p.cont) ⟨y,hx⟩

theorem probe_of_model {E : Type} [NormedRing E] [NormedAlgebra ℝ E]
    [FiniteDimensional ℝ E] {L : Type} [MetricSpace L] [Group L] [CompactSpace L]
    [IsTopologicalGroup L] (ρ : Model L E) : Probed L := by
  intro V hv
  exact ⟨⟨L,inferInstance,inferInstance,inferInstance,inferInstance,E,inferInstance,
    inferInstance,inferInstance,ρ,MonoidHom.id _,continuous_id,surjective_id⟩,V,hv,Set.Subset.rfl⟩

end Katznelson.Lifting
end
