module
public import Revision.XWContinuous
public import Revision.XWAngle

/-! Equality of integrals of the characters determines equality for all continuous tests on the torus. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : System X} {r : ℤ}

open UnitAddTorus
variable {J : Type} [Fintype J]

theorem same (μ : Measure X) [IsProbabilityMeasure μ] (P Q : C(X,UnitAddTorus J))
    (h : ∀ w : J → ℤ, (∫ x, mFourier w (P x) ∂μ) = ∫ x, mFourier w (Q x) ∂μ)
    (g : C(UnitAddTorus J,ℂ)) :
    (∫ x, g (P x) ∂μ) = ∫ x, g (Q x) ∂μ := by
  let A := {f : C(UnitAddTorus J,ℂ) | (∫ x, f (P x) ∂μ) = ∫ x, f (Q x) ∂μ}
  have hi (R : C(X,UnitAddTorus J)) (f : C(UnitAddTorus J,ℂ)) :
      Integrable (fun x => f (R x)) μ :=
    (f.continuous.comp R.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : (Submodule.span ℂ (Set.range (mFourier (d:=J))) : Set C(UnitAddTorus J,ℂ)) ⊆ A := by
    intro f hf
    refine Submodule.span_induction (p:=fun f _ => f ∈ A) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨w,rfl⟩
      exact h w
    · simp [A]
    · intro f g _ _ hf hg
      simp only [A,Set.mem_ofPred_eq,ContinuousMap.add_apply] at *
      rw [integral_add (hi P f) (hi P g),integral_add (hi Q f) (hi Q g),hf,hg]
    · intro a f _ hf
      simp only [A,Set.mem_ofPred_eq,ContinuousMap.smul_apply,integral_smul] at *
      rw [hf]
  have hc : IsClosed A := isClosed_eq (cont_avg μ P) (cont_avg μ Q)
  have ht : g ∈ (Submodule.span ℂ (Set.range (mFourier (d:=J)))).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]; trivial
  exact closure_minimal hs hc ht


end Katznelson.Lifting.Averaging.Phase
end
