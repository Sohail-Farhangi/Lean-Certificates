module

public import PMix.TraceCriterion

/-! # A nonconstant function must vary on vertical trajectories -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}

variable {α : Type*} [MeasurableSpace α] [MeasurableSpace.CountablySeparated α]
  [Nonempty α] {f : C.Points → α}

theorem varies (he : C.VErgodic ν) (hf : Measurable f)
    (hn : ¬ ∃ c, ∀ᵐ p ∂ν, f p.1 = c) :
    ∃ᶠ p in ae ν, ∃ s t, s < t ∧ f (C.V.move s p.1) ≠ f (C.V.move t p.1) := by
  by_contra hh
  have h := not_frequently.mp hh
  apply hn
  change ∃ c, (f ∘ Prod.fst : C.Pair → α) =ᵐ[ν] Function.const C.Pair c
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet
    (fun U hU ↦ he _ (hU.preimage (hf.comp measurable_fst)).nullMeasurableSet ?_)
  intro t
  filter_upwards [h] with p hp
  have hc : f (C.V.move t p.1) = f (C.V.move 0 p.1) := by
    rcases lt_trichotomy t 0 with h₁|h₁|h₁
    · exact Classical.byContradiction fun he' ↦ hp ⟨_,_,h₁,he'⟩
    · rw [h₁]
    · exact Classical.byContradiction fun he' ↦ hp ⟨_,_,h₁,Ne.symm he'⟩
  rw [C.V.zero] at hc
  apply propext
  change f (C.V.move t p.1) ∈ U ↔ f p.1 ∈ U
  rw [hc]

end PMix.Sectors.Board.Rows
