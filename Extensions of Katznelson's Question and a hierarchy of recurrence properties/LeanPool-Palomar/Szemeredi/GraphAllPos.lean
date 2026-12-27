module
public import Szemeredi.GraphReindex

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # The extension on all positive grid indices -/
open Seeds.Grid MeasurableSpace
namespace Replicas

variable {d : ℕ} {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    [CountablyGenerated Z] [CountablyGenerated (Cell (Face d) Y)]
    {ρ ν : ProbabilityMeasure (Cell (Face d) Y)}
    {L : Cell (Face d) Y → Z} (K : Hierarchy.Keys ρ)

theorem split_full [MeasurableEq Y] (H : Hierarchy ρ ν) (hL : Measurable L) :
    Split (gridRef K : Measure _) (scope id allPos) (scope L allPos) := by
  have hz : 0 ∉ sparse := by rintro ⟨i,hi⟩; omega
  have G := gridLaw K H
  have h := Replicas.split G hL sparse_inf spare_inf hz
  have h0 : 0 ∉ allPos := fun he => he rfl
  have hf := code_meas (d := d) (measurable_id (α := Cell (Face d) Y))
  have hf' (I) : scope (id : Cell (Face d) Y → Cell (Face d) Y) allPos I ≤
      (inferInstance : MeasurableSpace (space d Y)) := Seeds.Array.field_le hf _
  have ha (I) : scope L allPos I ≤ (inferInstance : MeasurableSpace (space d Y)) :=
    (subgrid hL _).trans (hf' _)
  have hj : Seeds.Array.Exchangeable (gridRef K : Measure _) (codes (id : Cell (Face d) Y → _)) :=
    fun σ _ => ⟨_,G.exchange σ,code_rename σ⟩
  refine ⟨hf',subgrid hL,fun _ _ h => Seeds.Array.scope_mono h,
    fun _ _ h => Seeds.Array.scope_mono h,Seeds.Array.separate_scope allPos_inf (fun _ => h0) hf hj,?_⟩
  intro i
  apply relative_map (twice_mp K) (ha _) (Seeds.localField_le _ hf' _) (Seeds.localField_le _ ha _)
  rw [double_scope,local_comap,local_comap]
  simp only [double_scope]
  exact h.labels i

end Replicas
end Szemeredi.Graph
