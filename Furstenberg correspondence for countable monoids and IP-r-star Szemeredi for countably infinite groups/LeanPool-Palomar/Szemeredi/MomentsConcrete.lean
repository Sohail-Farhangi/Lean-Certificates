module

public import Szemeredi.MomentsBoxes
public import Szemeredi.MomentsSection

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward Set TopologicalSpace
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction box)

variable {Ω J X S : Type*} [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {j : J}

variable [Fintype J] [Semigroup S] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
  {D : FaceAction S J X} {ν : ProbabilityMeasure (Cell J X)}
  {q : Ultrafilter S} {z : Ω → Pair J X}
  (hd : D.consistent ν)
  (hz : MeasurePreserving z μ (Szemeredi.Graph.limit q (D.motion.graph ν) : Measure (Pair J X)))

/-! ## Actual graph limits give the scalar graph used in elimination
We allow extensions of the joint graph by auxiliary randomness for redraws. -/

include hz in
theorem input_mp : MeasurePreserving (Prod.fst ∘ z) μ (ν : Measure (Cell J X)) :=
  (Szemeredi.Graph.limit_fixed q continuous_fst (D.motion.input ν)).comp hz

include hd hz in
theorem old_mp (j : J) : MeasurePreserving (oldAt z j) μ (D.marg j : Measure X) :=
  (hd j).comp (input_mp hz)

include hd hz in
theorem new_mp (j : J) : MeasurePreserving (newAt z j) μ (D.marg j : Measure X) :=
  (Szemeredi.Graph.limit_fixed q ((continuous_apply j).comp continuous_snd)
    (D.graph_mp hd j)).comp hz

include hd hz in
theorem rectangle_limit (a b : Box j X) {A : Set Ω} (ha : MeasurableSet[inputs z] A)
    {B : Set X} (hb : MeasurableSet B) :
    Tendsto (fun s => μ.real (A ∩ (atTime D z s a b ∩ (oldAt z j ⁻¹' (D.act s j ⁻¹' B)))))
      q (𝓝 (μ.real (A ∩ (both z a b ∩ (newAt z j ⁻¹' B))))) := by
  obtain ⟨E, he, rfl⟩ := ha
  have h₁ := Szemeredi.Graph.Test.marginal continuous_fst (D.motion.input ν) he
  have h₂ := (Szemeredi.Graph.Test.marginal continuous_fst (D.motion.input ν) a.measurable).inter
    (D.proper hd _ b.mem_boxes)
  have h₃ := Szemeredi.Graph.Test.marginal ((continuous_apply j).comp continuous_snd)
    (D.graph_mp hd j) hb
  let F : Set (Pair J X) := Prod.fst ⁻¹' E ∩
    (both (id : Pair J X → Pair J X) a b ∩ (newAt id j ⁻¹' B))
  have hF : Szemeredi.Graph.Test (D.motion.graph ν) F := h₁.inter (h₂.inter h₃)
  have hlim := hF.tendsto (Szemeredi.Graph.limit_tendsto q (D.motion.graph ν))
  change Tendsto _ _ (𝓝 (μ.real (z ⁻¹' F)))
  rw [hz.measureReal_preimage hF.measurable.nullMeasurableSet]
  apply hlim.congr'
  refine Eventually.of_forall fun s => ?_
  let G : Set (Cell J X) := (fun x => (x, D.motion.act s x)) ⁻¹' F
  have hg : MeasurableSet G := hF.measurable.preimage (D.motion.mp ν s).measurable
  have heq : (Prod.fst ∘ z) ⁻¹' G =
      (Prod.fst ∘ z) ⁻¹' E ∩ (atTime D z s a b ∩ oldAt z j ⁻¹' (D.act s j ⁻¹' B)) := by
    ext t
    simp only [G, F, both, newAt, oldAt, old, atTime, mem_preimage, mem_inter_iff,
      id_eq, Function.comp_apply, Box.inter_box]
    rfl
  dsimp only
  rw [← heq, (input_mp hz).measureReal_preimage hg.nullMeasurableSet]
  exact ((D.motion.mp ν s).measureReal_preimage hF.measurable.nullMeasurableSet).symm

variable [IsProbabilityMeasure μ]

set_option maxHeartbeats 1000000 in
theorem scalar_limit (a b : Box j X) {f : H μ} (hf : AEStronglyMeasurable[inputs z] f μ)
    (e : H (D.marg j : Measure X)) :
    Tendsto (fun s => ⟪f, weight ((tag μ D hz.measurable a b).oldBound s)
      (pull (old_mp hd hz j) (U (D.mp s j) e))⟫) q
      (𝓝 ⟪f, weight (tag μ D hz.measurable a b).obsBound (pull (new_mp hd hz j) e)⟫) := by
  refine limit_of_indicators (hR := fun s => D.mp s j) (inputs_le hz.measurable)
    (tag μ D hz.measurable a b) le_rfl ?_ hf e
  intro A ha B hb
  have ho (s : S) : U (D.mp s j) (ind _ hb 1) = ind _ (hb.preimage (D.mp s j).measurable) 1 :=
    pull_ind (hx := D.mp s j) hb
  have h₁ (s : S) : (tag μ D hz.measurable a b).old s =
      ind μ (old_le hz.measurable _ (atTime_meas D a b s)) 1 := rfl
  have h₂ : (tag μ D hz.measurable a b).obs =
      ind μ (both_le hz.measurable _ (both_meas a b)) 1 := rfl
  simp only [ho, pull_ind, weight_ind _ _ _ (h₁ _), weight_ind _ _ _ h₂, ind_pair]
  exact rectangle_limit hd hz a b ha hb

/-- An arbitrary auxiliary extension of the actual finite graph law supplies all
the scalar identities needed at the selected node. -/
def data (j : J) :
    Graph (old_mp hd hz j) (new_mp hd hz j) (fun s => D.mp s j) q
      (old_le (j := j) hz.measurable) (both_le (j := j) hz.measurable)
      (inputs_le hz.measurable) where
  oldLe := old_inputs
  faceLe := oldAt_le
  retain := old_both
  tests := family μ D hz.measurable j
  closed := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact ⟨a.inter c, b.inter d, tag_times μ D hz.measurable a b c d⟩
  other := by
    rintro _ ⟨a, b, rfl⟩ s
    exact ind_base (old_le hz.measurable _ (atTime_meas D a b s)) (atTime_meas D a b s) 1
  obs := by
    rintro _ ⟨a, b, rfl⟩
    exact ind_base (both_le hz.measurable _ (both_meas a b)) (both_meas a b) 1
  separate := family_separate μ D hz.measurable
  limit := by
    rintro _ ⟨a, b, rfl⟩ _ hf e
    exact scalar_limit hd hz a b hf e

end Szemeredi.Moments.Grid
