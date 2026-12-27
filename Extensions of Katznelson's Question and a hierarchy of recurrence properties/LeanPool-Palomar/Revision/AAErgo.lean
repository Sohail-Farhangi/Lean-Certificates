module
public import Revision.AAction

/-! A joint-invariant event criterion in the two-sided plane. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
namespace Plane
variable (P : Plane)

theorem ergodic_of (h : ∀ C : Set P.X, MeasurableSet C → (∀ v x, P.S v x ∈ C ↔ x ∈ C) →
    0 < P.μ C → 0 < P.μ Cᶜ → False) : P.ergodic := by
  intro A B ha hb ha' hb'
  let C := ⋃ v, P.S v ⁻¹' B
  have hc : MeasurableSet C := MeasurableSet.iUnion fun v => (P.mp v).measurable hb
  have hc' : 0 < P.μ C := hb'.trans_le (measure_mono (fun x hx =>
    mem_iUnion.mpr ⟨0,show P.S 0 x ∈ B by rwa [P.zero]⟩))
  have hi (v : Pair) (x : P.X) : P.S v x ∈ C ↔ x ∈ C := by
    simp only [C,mem_iUnion,Set.mem_preimage,← P.add]
    exact ⟨fun ⟨a,ha⟩ => ⟨a+v,ha⟩,fun ⟨a,ha⟩ => ⟨a-v,by simpa⟩⟩
  by_contra! hn
  have hz : P.μ (A ∩ C) = 0 := by
    rw [show A ∩ C = ⋃ v, A ∩ P.S v ⁻¹' B from inter_iUnion _ _]
    exact measure_iUnion_null fun v => le_antisymm (hn v) bot_le
  apply h C hc hi hc'
  by_contra! hf
  have hs : A ⊆ (A ∩ C) ∪ Cᶜ := fun x hx => by by_cases h' : x ∈ C <;> simp [hx,h']
  exact (ha'.trans_le ((measure_mono hs).trans (measure_union_le _ _))).not_ge
    (by rw [hz,zero_add]; exact hf)

end Plane

end Katznelson.Lifting.Averaging
end
