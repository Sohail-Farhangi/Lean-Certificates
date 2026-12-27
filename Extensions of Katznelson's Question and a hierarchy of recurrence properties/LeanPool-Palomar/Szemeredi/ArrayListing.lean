module
public import Szemeredi.ArraySuccess
public import Szemeredi.MomentsMarkedLaws

/-! # Visible realization of a limiting motion on a replicated grid -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace TopologicalSpace
open scoped Classical

namespace Szemeredi.Moments.Listing

open Szemeredi.Graph (Face Cell Hierarchy FaceAction limit_fixed)
open Szemeredi.Graph.Hierarchy (Keys)
open Seeds.Grid (Trial Full Node cell each uses visibleRule Success local_realization Solution)

variable {d : ℕ} {X Z S : Type} [MeasurableSpace X] [MeasurableSpace Z] [Semigroup S]
  {ρ ν : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ) (D : FaceAction S (Face d) X)
  (F : Family d S) (q : Ultrafilter S)

attribute [local instance] Ultrafilter.mul

abbrev before (x : Record X) := x.1
abbrev after (x : Record X) := x.2.1

theorem before_meas : Measurable (before (X := X)) := measurable_fst
theorem after_meas : Measurable (after (X := X)) := measurable_fst.comp measurable_snd

variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X] [StandardBorelSpace X]

theorem center_inputs (h : Hierarchy ρ ν) :
    MeasurePreserving (each before)
      (originLaw (reference K D F q) : Measure (Cell (Face d) (Record X)))
      (ρ : Measure (Cell (Face d) X)) ∧
    MeasurePreserving (each before)
      (originLaw (witness K D F q ν) : Measure (Cell (Face d) (Record X)))
      (ν : Measure (Cell (Face d) X)) := by
  obtain ⟨hr,hw⟩ := center_graphs K D F q h
  exact ⟨(limit_fixed q continuous_fst (D.motion.input ρ)).comp hr,
    (limit_fixed q continuous_fst (D.motion.input ν)).comp hw⟩

variable [Nonempty X] [StandardBorelSpace Z] {L : Cell (Face d) X → Z}

set_option maxHeartbeats 900000 in
theorem realize (hc : Captures K D F) (h : Hierarchy ρ ν)
    (hr : D.consistent ρ) (hw : D.consistent ν) (ht : D.motion.Sends ρ ρ q)
    (hi : q * q = q) (hl : Measurable[((D.proper hr).join ht).factor] L) :
    ∃ W : Trial d (Record X) → Full d X, uses W ∧
      Success K (originLaw (reference K D F q)) L before after (visibleRule K W) ∧
      Success K (originLaw (witness K D F q ν)) L before after (visibleRule K W) := by
  have hL : Measurable L := hl.mono ((D.proper hr).join ht).factor_le le_rfl
  have hh : Hierarchy ρ ρ := by
    refine ⟨h.relative,?_,fun _ => rfl⟩
    intro i j hj
    obtain ⟨f,hf,he,_⟩ := h.restrict i j hj
    exact ⟨f,hf,he,he⟩
  have hs : Seeds.Grid.Symmetric (reference K D F q : Measure (Full d (Record X))) :=
    fun σ _ => exchange K D F q σ
  obtain ⟨W,hu,h₁,h₂,_⟩ := local_realization K before_meas after_meas hL
    (originLaw_mp (reference K D F q)) (center_hierarchy K D F q hc h hr hw)
    (base K D F q hc h hr hw) hs (labels_eq K D F q h hr ht hi hl)
  obtain ⟨hr',hw'⟩ := center_inputs K D F q h
  exact ⟨W,hu,Solution.success K hh hr' before_meas after_meas hu h₁ hL,
    Solution.success K h hw' before_meas after_meas hu h₂ hL⟩

end Szemeredi.Moments.Listing
