module

public import Szemeredi.MomentsStage

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward Set TopologicalSpace
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction box)


/-! ## Conditional moments on upper sets of nodes -/

variable {J : Type*} [PartialOrder J]

/-- Every node containing a member of U is in U. -/
def Upper (U : Finset J) : Prop := ∀ i ∈ U, ∀ j, i ≤ j → j ∈ U

/-- Maximality among the unintegrated nodes. -/
def Exposed (U : Finset J) (i : J) : Prop := i ∉ U ∧ ∀ j, i < j → j ∈ U

variable [DecidableEq J] [WellFoundedLT J]

theorem upper_induct {P : Finset J → Prop} (h₀ : P ∅)
    (step : ∀ V i, Upper V → Exposed V i → P V → P (insert i V))
    (U : Finset J) (hu : Upper U) : P U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h | h
    · exact h.symm ▸ h₀
    obtain ⟨i, hi, hmin⟩ := exists_minimal_of_wellFoundedLT (fun x => x ∈ U) h
    have hv : Upper (U.erase i) := by
      intro j hj k hjk
      obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
      refine Finset.mem_erase.mpr ⟨?_, hu _ hj _ hjk⟩
      intro hki
      subst k
      exact hji (le_antisymm hjk (hmin hj hjk))
    have he : Exposed (U.erase i) i := by
      refine ⟨Finset.notMem_erase _ _, fun j hij => ?_⟩
      exact Finset.mem_erase.mpr ⟨hij.ne', hu _ hi _ hij.le⟩
    simpa only [Finset.insert_erase hi] using
      step _ _ hv he (ih _ (Finset.erase_ssubset hi) hv)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {π : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
  {a b : Finset J → Ω' → ℝ} {c d : Finset J → Ω → ℝ}

/-- Conditional moments for a reference graph. At each exposed node the
data are a finite-graph presentation, face and parent laws, paired local
sections and a conditional redraw, as specified in Stage. -/
theorem reference_moments
    (hinit : a ∅ =ᵐ[π] b ∅)
    (steps : ∀ U i, Upper U → Exposed U i →
      Stage π π (a U) (b U) (a U) (b U) (a (insert i U)) (b (insert i U)))
    (U : Finset J) (hu : Upper U) : a U =ᵐ[π] b U := by
  exact upper_induct (P := fun V => a V =ᵐ[π] b V) hinit
    (fun V i hv he h => (steps V i hv he).run h h) U hu

/-- Conditional moments for the reference and the witness. Use outside i
for the assertion that i involves a nonorigin index. Only such nodes need a
fresh law in the witness graph. The two initial identities are delivered
by Grid.initial on proper cells, omitting the origin in the witness. -/
theorem conditional_moments (outside : J → Prop)
    (h₀ : a ∅ =ᵐ[π] b ∅)
    (h₁ : c ∅ =ᵐ[μ] d ∅)
    (refSteps : ∀ U i, Upper U → Exposed U i →
      Stage π π (a U) (b U) (a U) (b U) (a (insert i U)) (b (insert i U)))
    (witSteps : ∀ U i, Upper U → Exposed U i → (∀ j ∈ U, outside j) → outside i →
      Stage π μ (a U) (b U) (c U) (d U) (c (insert i U)) (d (insert i U))) :
    (∀ U, Upper U → a U =ᵐ[π] b U) ∧
      ∀ U, Upper U → (∀ i ∈ U, outside i) → c U =ᵐ[μ] d U := by
  have h := reference_moments h₀ refSteps
  refine ⟨h, upper_induct (P := fun V => (∀ i ∈ V, outside i) → c V =ᵐ[μ] d V)
    (fun _ => h₁) ?_⟩
  intro V i hv he ih hout
  have hv' : ∀ j ∈ V, outside j := fun j hj => hout j (Finset.mem_insert_of_mem hj)
  exact (witSteps V i hv he hv' (hout i (Finset.mem_insert_self _ _))).run
    (h V hv) (ih hv')

end Szemeredi.Moments.Grid
