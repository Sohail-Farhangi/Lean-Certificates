module

public import Szemeredi.MomentsFinite
public import Szemeredi.ArrayInheritance

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace TopologicalSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell Face FaceAction coordinate field Hierarchy Motion field_le)
open Szemeredi.Seeds (RelativeTo localField le_localField observed observed_pi)
open Szemeredi.Seeds.Grid (Node support cell address origin support_cell cell_address cell_of_le)

variable {d : ℕ} {X S : Type} [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν : ProbabilityMeasure (Cell (Face d) X)} {α β : ProbabilityMeasure (Cell (Node d) X)}
  {D : FaceAction S (Face d) X} {q : Ultrafilter S}
  {I : Type} [Fintype I]

attribute [local instance] Ultrafilter.mul


/-! ## Simultaneous motion of the replicated proper faces -/

def view (s : Fin d → ℕ) (x : Cell (Node d) X) : Cell (Face d) X := x ∘ cell s

theorem view_meas (s : Fin d → ℕ) : Measurable (view (X := X) s) :=
  Measurable.of_eval fun i => measurable_pi_apply (cell s i)

def inside (s : Fin d → ℕ) : Set (Node d) := range (cell s)

theorem inside_lower (s : Fin d → ℕ) : IsLowerSet (inside s) := by
  rintro _ i hi ⟨j,rfl⟩
  exact ⟨support i,cell_of_le hi⟩

theorem field_range {J P : Type} (X : Type) [MeasurableSpace X] (p : P → J) :
    field X (range p) = observed (fun x : Cell J X => x ∘ p) := by
  rw [observed_pi]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    obtain ⟨j, rfl⟩ := hi
    exact le_iSup (fun j => coordinate X (p j)) j
  · exact iSup_le fun j => le_localField (coordinate X) (show p j ∈ range p from mem_range_self j)

theorem field_view (X : Type) [MeasurableSpace X] (s : Fin d → ℕ) :
    field X (inside s) = observed (view (X := X) s) := field_range X (cell s)

theorem field_fullcut {J : Type} (X : Type) [MeasurableSpace X] (A : Finset J) :
    field X (A : Set J) = observed (cut (X := X) A) := by
  have he := field_range X (fun i : A => i.val)
  have e : range (fun i : A => i.val) = (A : Set J) := by
    ext i
    exact ⟨by rintro ⟨k,rfl⟩; exact k.prop, fun hi => ⟨⟨i,hi⟩,rfl⟩⟩
  rw [e] at he
  exact he

theorem inside_fresh (H : GridLaw ρ ν α β) {j : Node d} (hj : j ∉ inside 0) :
    FreeOn β j := by
  apply H.witness_fresh
  intro he
  have e : address j = 0 := by
    ext i
    unfold address
    cases h : j.val i with
    | none => rfl
    | some n => exact he i n h
  exact hj ⟨support j,by rw [← e,cell_address]⟩

def replicate (D : FaceAction S (Face d) X) : FaceAction S (Node d) X where
  act s i := D.act s (support i)
  marg i := D.marg (support i)
  comp s t i x := D.comp s t (support i) x
  mp s i := D.mp s (support i)

theorem replicate_act (D : FaceAction S (Face d) X) (s : Fin d → ℕ) (t : S) (i : Face d) :
    (replicate D).act t (cell s i) = D.act t i := by
  simp only [replicate,support_cell]

theorem GridLaw.replicate_consistent (H : GridLaw ρ ν α β)
    (hr : D.consistent ρ) (hw : D.consistent ν) :
    (replicate D).consistent α ∧ (replicate D).consistent β := by
  have h {γ : ProbabilityMeasure (Cell (Node d) X)} {δ : ProbabilityMeasure (Cell (Face d) X)}
      (hD : D.consistent δ) (j : Node d)
      (hm : MeasurePreserving (view (address j)) (γ : Measure (Cell (Node d) X))
        (δ : Measure (Cell (Face d) X))) :
      MeasurePreserving (fun x => x j) (γ : Measure (Cell (Node d) X))
        ((replicate D).marg j : Measure X) := by
    simpa only [Function.comp_def, view, cell_address, replicate] using (hD (support j)).comp hm
  refine ⟨fun j => h hr j (H.reference (address j)),fun j => ?_⟩
  by_cases hs : address j = 0
  · apply h hw j
    rw [hs]
    exact H.witness
  exact h hr j (H.off _ hs)

omit [Fintype I] in
theorem same_views {γ : ProbabilityMeasure (Cell (Node d) X)} (H : GridLaw ρ ν α β)
    (s : I → Fin d → ℕ)
    (hp : ∀ t, MeasurePreserving (view t) (γ : Measure (Cell (Node d) X))
      (ρ : Measure (Cell (Face d) X))) : SameOn α γ (fun i => inside (s i)) := by
  intro i A ha
  rw [field_view] at ha
  obtain ⟨B,hB,rfl⟩ := ha
  exact ((hp (s i)).measure_preimage hB.nullMeasurableSet).trans
    ((H.reference (s i)).measure_preimage hB.nullMeasurableSet).symm

variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]

omit [Fintype I] in
theorem GridLaw.assumptions (H : GridLaw ρ ν α β) (h : Hierarchy ρ ν)
    (hr : D.consistent ρ) (hw : D.consistent ν) (ht : D.motion.Sends ρ ρ q)
    (hs : D.motion.Sends ν ρ q) (hi : q * q = q) (s : I → Fin d → ℕ) :
    Assumptions (replicate D) q α β (fun i => inside (s i)) := by
  obtain ⟨hα,hβ⟩ := H.replicate_consistent hr hw
  have hp (t : Fin d → ℕ) := project_outputs q (H.reference t) (replicate_act D t) hr ht
  have hw' (t : Fin d → ℕ) :
      MeasurePreserving (view t) (outputs (replicate D) q β : Measure (Cell (Node d) X))
        (ρ : Measure (Cell (Face d) X)) := by
    by_cases he : t = 0
    · subst t
      exact project_outputs q H.witness (replicate_act D 0) hw hs
    exact project_outputs q (H.off _ he) (replicate_act D t) hr ht
  refine ⟨hi, fun i => inside_lower _, hα, hβ, H.hierarchy h β ?_,
    H.hierarchy h _ (fun t => Or.inl (hp t)), H.hierarchy h _ (fun t => Or.inl (hw' t)),
    same_views H s hp,same_views H s hw'⟩
  intro t
  by_cases he : t = 0
  · subst t
    exact Or.inr H.witness
  exact Or.inl (H.off _ he)

end Szemeredi.Moments.Grid
