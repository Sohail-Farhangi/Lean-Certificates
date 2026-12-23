module
public import Witness.CoverTargets
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
/-! Approximation by finite tower profiles, together with representatives. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C)

def profiles : Submodule ℂ (Lp ℂ 2 C.law) where
  carrier := {x | ∃ (j : ℕ) (f : Point X → ℂ), B.Reads j f ∧ ⇑x =ᵐ[C.law] f}
  zero_mem' := ⟨0,0,fun _ _ _ => rfl,Lp.coeFn_zero ..⟩
  add_mem' := by
    rintro x y ⟨j,f,hf,hx⟩ ⟨k,g,hg,hy⟩
    refine ⟨max j k,f+g,?_,(Lp.coeFn_add x y).trans (hx.add hy)⟩
    intro a b he
    simp only [Pi.add_apply,hf.higher (le_max_left j k) he,hg.higher (le_max_right j k) he]
  smul_mem' := by
    rintro c x ⟨j,f,hf,hx⟩
    refine ⟨j,c • f,?_,(Lp.coeFn_smul c x).trans ?_⟩
    · intro a b he
      simp only [Pi.smul_apply,hf he]
    · filter_upwards [hx] with a ha
      exact congrArg (c • ·) ha

theorem approximate (x : Lp ℂ 2 C.law) :
    ∃ (u : ℕ → Lp ℂ 2 C.law) (k : ℕ → ℕ) (f : ℕ → Point X → ℂ),
      Tendsto u atTop (𝓝 x) ∧ (∀ i, B.Reads (k i) (f i)) ∧ ∀ i, ⇑(u i) =ᵐ[C.law] f i := by
  have h : x ∈ B.profiles.topologicalClosure := by
    refine cylinder_induction B.obs_exhausts (fun y => y ∈ B.profiles.topologicalClosure)
      ?_ (fun _ _ => B.profiles.topologicalClosure.add_mem)
      B.profiles.isClosed_topologicalClosure x
    intro j D c
    apply B.profiles.le_topologicalClosure
    refine ⟨j,_,?_, indicatorConstLp_coeFn⟩
    intro a b he
    have hab : a ∈ B.obs j ⁻¹' D ↔ b ∈ B.obs j ⁻¹' D := by rw [mem_preimage,mem_preimage,he]
    by_cases ha : a ∈ B.obs j ⁻¹' D
    · rw [Set.indicator_of_mem ha,Set.indicator_of_mem (hab.mp ha)]
    · rw [Set.indicator_of_notMem ha,Set.indicator_of_notMem (mt hab.mpr ha)]
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (show x ∈ closure (B.profiles : Set (Lp ℂ 2 C.law)) from h)
  change ∀ i, ∃ j f, B.Reads j f ∧ ⇑(u i) =ᵐ[C.law] f at hu
  choose k f hr he using hu
  exact ⟨u,k,f,ht,hr,he⟩
end Witness.Tower.Plan
