module
public import Revision.RShared

/-! First minimize tangent dimension among subgroups containing a reduction. -/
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
theorem first (P : Subgroup K → Prop) (h : P ⊤) :
    ∃ H : Subgroup K, ∃ hc : IsClosed (H : Set K), P H ∧
      ∀ J : Subgroup K, ∀ hd : IsClosed (J : Set K), P J → J ≤ H →
        (matrices ρ H hc).tangent ≤ (matrices ρ J hd).tangent := by
  classical
  let D (n : ℕ) := ∃ H : Subgroup K, ∃ hc : IsClosed (H : Set K), P H ∧
    Module.finrank ℝ (matrices ρ H hc).tangent = n
  have hd : ∃ n, D n := ⟨_,⊤,by simp,h,rfl⟩
  obtain ⟨H,hc,hp,he⟩ := Nat.find_spec hd
  refine ⟨H,hc,hp,fun J hj hq hh => ?_⟩
  have hle := axes ρ hj hc hh
  apply le_of_eq
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  exact le_antisymm (Submodule.finrank_mono hle) (by
    rw [he]
    exact Nat.find_min' hd ⟨J,hj,hq,rfl⟩)

end Reduction

end Katznelson.Lifting
end
