module
public import Revision.XDKMeasurable
public import Revision.XDKMeasure

/-! Open-set returns for the full progression in every minimal system. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

open Paper Lifting
theorem topological (s : ℕ) {α : ℝ} (ha : Irrational α)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (T : X ≃ₜ X) (hm : ∀ x, Dense (Set.range fun n : ℤ => (T^n) x))
    {U : Set X} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ n ∈ band (s+1) α, ∃ x, ∀ i ≤ s, T^[i*n] x ∈ U := by
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ,hi⟩ := (action T).invariant_exists
  have hp := Skew.positive_for_minimal T ((minimal_iff T).mpr hm) μ hi ho hu
  let Z : Process := ⟨X,inferInstance,μ,inferInstance,action T,
    (action T).zero,(action T).add,hi⟩
  have hU : Z.Pos U := ⟨ho.measurableSet,hp⟩
  obtain ⟨n,hb,h⟩ := measurable s ha Z hU
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero h.ne'
  refine ⟨n,hb,x,fun i hi' => ?_⟩
  have hi'' : action T ((i:ℤ)*n) x ∈ U := hx i hi'
  rw [← Nat.cast_mul,at_nat] at hi''
  exact hi''

end Katznelson.Steps.Bands
end
