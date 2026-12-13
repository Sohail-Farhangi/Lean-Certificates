module
public import Szemeredi.ArrayLaws

/-!
# Enlargement of a countable list of binary observations

The closure is chosen before the ultrafilter. At each stage it includes
parent witnesses for finite rational-table tests and any specified
countable list of copies of each observation. Thus the same lists work
for every ultrafilter on the time parameter.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter MeasurableSpace
open scoped Topology
open Szemeredi.Seeds.Table

namespace Szemeredi.Seeds

variable {I Ω U : Type*} [m₀ : MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
    (S : Faces (μ : Measure Ω) U)

namespace Faces

def Ready (R : SearchRule (Obs I Ω) U) : Prop :=
  ∀ u (A P : Finset (Obs I Ω)) (q : (P → Bool) → ℚ) (D : Finset (Obs I Ω)), (A : Set (Obs I Ω)) ⊆ S.observations u →
    (P : Set (Obs I Ω)) ⊆ S.parents u → (D : Set (Obs I Ω)) ⊆ S.external u →
    (R u A P q D : Set (Obs I Ω)) ⊆ S.parents u ∧ ∀ s,
      |∫ x, score (readBit s) A P q D x ∂(μ : Measure Ω)| ≤
        |∫ x, score (readBit s) A P q (R u A P q D) x ∂(μ : Measure Ω)|

theorem ready_exists : ∃ R : SearchRule (Obs I Ω) U, S.Ready R := by
  classical
  have hx : ∀ u (A P : Finset (Obs I Ω)) (q : (P → Bool) → ℚ) (D : Finset (Obs I Ω)),
      ∃ K : Finset (Obs I Ω), (A : Set (Obs I Ω)) ⊆ S.observations u →
        (P : Set (Obs I Ω)) ⊆ S.parents u → (D : Set (Obs I Ω)) ⊆ S.external u →
        (K : Set (Obs I Ω)) ⊆ S.parents u ∧ ∀ s,
          |∫ x, score (readBit s) A P q D x ∂(μ : Measure Ω)| ≤
            |∫ x, score (readBit s) A P q K x ∂(μ : Measure Ω)| := by
    intro u A P q D
    by_cases h : (A : Set (Obs I Ω)) ⊆ S.observations u ∧
        (P : Set (Obs I Ω)) ⊆ S.parents u ∧ (D : Set (Obs I Ω)) ⊆ S.external u
    · obtain ⟨K,hK⟩ := S.physical_witness u A P q D h.1 h.2.1 h.2.2
      exact ⟨K,fun _ _ _ => hK⟩
    · exact ⟨∅,fun a b c => (h ⟨a,b,c⟩).elim⟩
  choose R hR using hx
  exact ⟨R,hR⟩

end Faces

namespace Lists

variable (L : Lists I Ω)

abbrev node (u : U) := L.visible (S.observations u)

theorem parent_sup (u : U) :
    L.visible (S.parents u) = ⨆ i, L.node S (S.lower u i) :=
  L.visible_iUnion _

theorem outside_sup (u : U) :
    L.visible (S.external u) = ⨆ v ∈ S.outside u, L.node S v := by
  refine le_antisymm (generateFrom_le ?_) (iSup_le fun v => iSup_le fun hv =>
    L.visible_mono (subset_iUnion₂_of_subset v hv Subset.rfl))
  rintro _ ⟨a,⟨ha,h⟩,rfl⟩
  obtain ⟨v,hv,hx⟩ := mem_iUnion₂.mp h
  have hv' : L.node S v ≤ ⨆ w ∈ S.outside u, L.node S w := le_iSup_of_le v (le_iSup_of_le hv le_rfl)
  exact hv' _ (event_meas L.coord ⟨ha,hx⟩)

/-- Every selected node contains the selected lists at its parents. -/
theorem lower_le (u : U) (i : Fin (S.dim u)) :
    L.node S (S.lower u i) ≤ L.node S u :=
  L.visible_mono (fun _ ha s => S.subset u i _ (ha s))

/-- Hierarchy of the limiting lists, in the conditional kernel
formulation. At rank zero the parent field is trivial. -/
def Hierarchy (p : Ultrafilter I) : Prop :=
  ∀ u, RelativeTo (L.law μ p : Measure L.Space) (L.node S u)
    (⨆ v ∈ S.outside u, L.node S v) (⨆ i, L.node S (S.lower u i))

theorem hierarchy_of_ready {R : SearchRule (Obs I Ω) U} (hr : S.Ready R)
    (hc : ∀ u (A : Finset (Obs I Ω)), (A : Set (Obs I Ω)) ⊆ L.tests →
      ∀ P : Finset (Obs I Ω), (P : Set (Obs I Ω)) ⊆ L.tests →
      ∀ q (D : Finset (Obs I Ω)), (D : Set (Obs I Ω)) ⊆ L.tests →
      (R u A P q D : Set (Obs I Ω)) ⊆ L.tests)
    (p : Ultrafilter I) : L.Hierarchy S p := by
  intro u
  rw [← L.parent_sup S u, ← L.outside_sup S u]
  refine relative_of_dominated L.coord L.measurable_coord
    (L.countable.mono inter_subset_left) (inter_subset_inter Subset.rfl (S.parents_external u)) ?_
  intro A ha P hp q D hd
  have ha' := ha.trans inter_subset_left
  have hp' := hp.trans inter_subset_left
  have hd' := hd.trans inter_subset_left
  obtain ⟨hK,hi⟩ := hr u A P q D (ha.trans inter_subset_right) (hp.trans inter_subset_right)
    (hd.trans inter_subset_right)
  have hK' := hc u A ha' P hp' q D hd'
  refine ⟨R u A P q D, subset_inter hK' hK, ?_⟩
  exact le_of_tendsto_of_tendsto'
    (L.score_tendsto μ p q ha' hp' hd').abs (L.score_tendsto μ p q ha' hp' hK').abs hi

end Lists

/-- Simultaneous enlargement, including closure under prescribed
countably many additional copies or transformations per bit. -/
theorem enlargement [Countable U] (extra : Obs I Ω → Set (Obs I Ω))
    (he : ∀ a, (extra a).Countable) {base : Set (Obs I Ω)} (hb : base.Countable) :
    ∃ L : Lists I Ω, base ⊆ L.tests ∧ (∀ a ∈ L.tests, extra a ⊆ L.tests) ∧
      ∀ p : Ultrafilter I, L.Hierarchy S p := by
  obtain ⟨R,hr⟩ := S.ready_exists (I := I)
  obtain ⟨F,hb',hf,he',hc⟩ := R.closure extra he hb
  let L : Lists I Ω := ⟨F,hf⟩
  exact ⟨L,hb',he',L.hierarchy_of_ready S hr hc⟩

end Szemeredi.Seeds
