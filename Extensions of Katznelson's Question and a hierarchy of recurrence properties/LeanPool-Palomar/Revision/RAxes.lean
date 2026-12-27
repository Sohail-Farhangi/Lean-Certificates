module
public import Revision.UMView
public import Revision.USDesc

/-! The tangent subspace of a closed subgroup, with its local logarithm test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open Curves NormedSpace
variable {K E : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  (ρ : Model K E)

def matrices (H : Subgroup K) (hc : IsClosed (H : Set K)) : MatrixSet E := by
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  exact Curves.image (ρ.rep.comp H.subtype) (ρ.cont.comp continuous_subtype_val)

omit [IsTopologicalGroup K] [NormedAlgebra ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem mem (H : Subgroup K) (hc : IsClosed (H : Set K)) (x : E) :
    x ∈ (matrices ρ H hc).S ↔ ∃ k ∈ H, ρ.rep k = x := by
  change (∃ k : H, ρ.rep (k : K) = x) ↔ _
  simp

omit [IsTopologicalGroup K] [FiniteDimensional ℝ E] in
theorem axes {H J : Subgroup K} (hc : IsClosed (H : Set K)) (hd : IsClosed (J : Set K))
    (h : H ≤ J) : (matrices ρ H hc).tangent ≤ (matrices ρ J hd).tangent := by
  intro v hv t
  obtain ⟨k,hk,he⟩ := (mem ρ H hc _).mp (hv t)
  exact (mem ρ J hd _).mpr ⟨k,h hk,he⟩

end Reduction

end Katznelson.Lifting
end
