module
public import Revision.UMHaar

/-! Averaging preserves the equivalence class and the centered displacement property. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
open Curves NormedSpace
variable {A : Register} {K E : Type} [Group K] [MetricSpace K] [NormedRing E]
    [NormedAlgebra ℝ E] [CompleteSpace E] [CompactSpace K] [IsTopologicalGroup K]
    (P : Pack A K) (ρ : Model K E)
variable [FiniteDimensional ℝ E]

theorem central_lift {v : A.Row → E} (hv : v ∈ ρ.lie (L P) (closed_L P)) :
    ∃ w, w-v ∈ ρ.lie P.H P.closed ∧ Smooth (A:=A) w ∧
      w ∈ ρ.lie (L P) (closed_L P) ∧ ∀ r k, Commute (w r) (ρ.rep k) := by
  let _ : MeasurableSpace K := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := CompactGrid.law
  obtain ⟨u,hu,hs,hl⟩ := poly_lift P ρ hv
  let w := fun r => ρ.average μ (u r)
  have hw : w-u ∈ ρ.lie P.H P.closed := by
    intro F _
    apply ρ.avg_in μ _ (fun i : F => u i.val)
    exact fun k => ρ.restricted _ _ (lie_conj P ρ hl k) F
  refine ⟨w,?_,?_,?_,fun r k => ρ.central μ _ k⟩
  · simpa using (ρ.lie P.H P.closed).add_mem hw hu
  · intro r φ
    simpa only [LinearMap.comp_apply,map_sub] using! hs r (φ.comp (ρ.average μ))
  have hh : w-u ∈ ρ.lie (L P) (closed_L P) := by
    apply ρ.of_sections
    intro t
    obtain ⟨x,hx,h⟩ := ρ.section_exp P.H P.closed hw t
    exact ⟨x,H_le P hx,h⟩
  simpa using (ρ.lie (L P) (closed_L P)).add_mem hh hl

end Stability

end RegisterAction

end Katznelson.Lifting
end
