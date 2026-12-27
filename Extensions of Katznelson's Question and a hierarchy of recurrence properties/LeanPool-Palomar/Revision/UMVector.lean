module
public import Revision.UMShift
public import Revision.UMCoords

/-! Choosing polynomial tangent representatives before projection onto the center. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
open Curves NormedSpace
variable {A : Register} {K E : Type} [Group K] [TopologicalSpace K] [NormedRing E]
    [NormedAlgebra ℝ E] [CompleteSpace E] [CompactSpace K] [IsTopologicalGroup K]
    (P : Pack A K) (ρ : Model K E)

variable [FiniteDimensional ℝ E]

theorem poly_lift {v : A.Row → E} (hv : v ∈ ρ.lie (L P) (closed_L P)) :
    ∃ u, u-v ∈ ρ.lie P.H P.closed ∧ Smooth (A:=A) u ∧
      u ∈ ρ.lie (L P) (closed_L P) := by
  have hs (a : A.Row) (w) (hw : w ∈ ρ.lie P.H P.closed) :
      (fun r => w (r+a)) ∈ ρ.lie P.H P.closed := by
    apply ρ.of_sections
    intro t
    obtain ⟨x,hx,he⟩ := ρ.section_exp P.H P.closed hw t
    exact ⟨shift A a x,P.steady a x hx,fun r => he (r+a)⟩
  have hd (w : A.Row → E)
      (h : ∀ F : Set A.Row, F.Finite → ∃ u ∈ ρ.lie P.H P.closed, ∀ a ∈ F, u a = w a) :
      w ∈ ρ.lie P.H P.closed := by
    intro F _
    obtain ⟨u,hu,he⟩ := h F (Set.toFinite _)
    rw [show (fun i : F => w i.val) = (fun i : F => u i.val) from
      funext fun i => (he i.val i.property).symm]
    exact ρ.restricted P.H P.closed hu F

  obtain ⟨u,hu,he⟩ := vector_polynomial (A:=A) (ρ.lie P.H P.closed) hs hd v (lie_shift P ρ hv)
  refine ⟨u,hu,he,?_⟩
  have hh : u-v ∈ ρ.lie (L P) (closed_L P) := by
    apply ρ.of_sections
    intro t
    obtain ⟨x,hx,h⟩ := ρ.section_exp P.H P.closed hu t
    exact ⟨x,H_le P hx,h⟩
  simpa using (ρ.lie (L P) (closed_L P)).add_mem hh hv

end Stability

end RegisterAction

end Katznelson.Lifting
end
