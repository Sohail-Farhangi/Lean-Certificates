module
public import Revision.XWFinite

/-! A single probability law meeting the closed conditions on all characters. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : System X} {r : ℤ}

variable [MetrizableSpace X] {I J : Type} [Fintype I]

theorem joint {p : I → Polynomial ℤ} (hp : Across (values p))
    {x : X} (hd : DenseRange (fun n => T n x))
    (F : J → C(X,UnitAddCircle)) (φ : J → (I → ℤ) →+ UnitAddCircle)
    (hF : ∀ j, read T x (F j) = φ j ∘ values p) :
    ∃ μ : ProbabilityMeasure X, ∀ j, μ ∈ Pure (F j) := by
  classical
  let t (D : Finset J) := {μ : ProbabilityMeasure X | ∀ j ∈ D, μ ∈ Pure (F j)}
  have hc (D : Finset J) : IsClosed (t D) := by
    simp only [t,Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => closed_pure _
  obtain ⟨μ,h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    (fun A B => ⟨A ∪ B,fun _ ha j hj => ha j (mem_union_left _ hj),
      fun _ hb j hj => hb j (mem_union_right _ hj)⟩)
    (finite_law hp hd F φ hF) (fun i => (hc i).isCompact) hc
  exact ⟨μ,fun j => (Set.mem_iInter.mp h {j}) j (by simp)⟩


end Katznelson.Lifting.Averaging.Phase
end
