module
public import Revision.RAxes

/-! A single local identity component test works simultaneously at equal tangent dimension. -/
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

omit [IsTopologicalGroup K] in
theorem shared (H : Subgroup K) (hc : IsClosed (H : Set K)) :
    ∃ U ∈ 𝓝 (1:K), ∀ J : Subgroup K, ∀ hd : IsClosed (J : Set K),
      (matrices ρ H hc).tangent ≤ (matrices ρ J hd).tangent → ∀ x ∈ U, x ∈ H → x ∈ J := by
  let _ := FiniteDimensional.proper_real E
  have ht : Tendsto ρ.rep (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using ρ.cont.tendsto 1
  let U := {x : K | (ρ.rep x ∈ (matrices ρ H hc).S →
    Curves.ln (ρ.rep x) ∈ (matrices ρ H hc).tangent) ∧ exp (Curves.ln (ρ.rep x)) = ρ.rep x}
  have hu : U ∈ 𝓝 (1:K) :=
    (ht.eventually (matrices ρ H hc).local_log).and (ht.eventually Curves.exp_ln)
  refine ⟨U,hu,fun J hd hij x hx hxH => ?_⟩
  have hl := hij (hx.1 ((mem ρ H hc _).mpr ⟨x,hxH,rfl⟩))
  have hv := hl (1:ℝ)
  rw [one_smul,hx.2] at hv
  obtain ⟨y,hy,he⟩ := (mem ρ J hd _).mp hv
  exact ρ.faith he ▸ hy

end Reduction

end Katznelson.Lifting
end
