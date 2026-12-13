module
public import Szemeredi.ArrayRealData

/-!
# Enlargement for countably many moving real observations

For every input law the joint limiting law includes both the selected
lists and the observations themselves. For a law agreeing on one
physical face, all events of its entire enlarged face keep their
reference probabilities.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Szemeredi.Seeds

variable {I Ω U J : Type*} [m₀ : MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
    (S : Faces (μ : Measure Ω) U)

structure Lists.Represents [Countable J] (L : Lists I Ω) (C : J → ℝ)
    (f : I → Ω → J → ℝ) (g : L.Space → J → ℝ) : Prop where
  hierarchy : ∀ p : Ultrafilter I, L.Hierarchy S p
  continuous : Continuous g
  bound : ∀ z j, |g z j| ≤ C j
  at_node : ∀ u j, (∀ s, Measurable[S.field u] (fun x => f s x j)) →
    Measurable[L.node S u] (fun z => g z j)
  lower : ∀ u i, L.node S (S.lower u i) ≤ L.node S u
  recover : ∀ s x, g (L.encode s x) = f s x
  law : ∀ (ν : ProbabilityMeasure Ω) (p : Ultrafilter I),
    Tendsto (fun s => ν.map (f s)) (p : Filter I) (𝓝 ((L.law ν p).map g))
  joint : ∀ (ν : ProbabilityMeasure Ω) (p : Ultrafilter I),
    Tendsto (fun s => ν.map (fun x => (L.encode s x, f s x))) (p : Filter I)
      (𝓝 ((L.law ν p).map (fun z => (z,g z))))
  witness : ∀ u (ν : ProbabilityMeasure Ω),
    (∀ D, MeasurableSet[S.field u] D → (ν : Measure Ω) D = (μ : Measure Ω) D) →
    ∀ (p : Ultrafilter I) D, MeasurableSet[L.node S u] D →
      (L.law ν p : Measure L.Space) D = (L.law μ p : Measure L.Space) D

theorem RealBits.Data.represents [Countable J] (P : RealBits.Data I Ω J) (L : Lists I Ω)
    (hr : P.codes.present L) (hh : ∀ p, L.Hierarchy S p) :
    L.Represents S P.bound P.value (P.read L) where
  hierarchy := hh
  continuous := P.continuous_read L
  bound := P.bound_read L
  at_node := fun _ _ => P.read_local L S hr
  lower := L.lower_le S
  recover := P.read_encode L hr
  law := P.law L hr
  joint := fun ν p => L.readout_tendsto ν p
    (continuous_id.prodMk (P.continuous_read L))
    (fun s x => Prod.ext rfl (P.read_encode L hr s x))
  witness := L.witness_face S

/-- The real-observation form of enlargement. Arbitrary initial binary
observations and countable closure rules can be included at the same
time. The node assignment need not be injective. -/
theorem real_enlargement [Countable U] [Countable J]
    (loc : J → U) (C : J → ℝ) (hc : ∀ j, 0 ≤ C j)
    (f : I → Ω → J → ℝ) (hf : ∀ j s, Measurable[S.field (loc j)] (fun x => f s x j))
    (hb : ∀ j s x, |f s x j| ≤ C j)
    (extra : Obs I Ω → Set (Obs I Ω)) (he : ∀ a, (extra a).Countable)
    {base : Set (Obs I Ω)} (hbase : base.Countable) :
    ∃ (L : Lists I Ω) (g : L.Space → J → ℝ), base ⊆ L.tests ∧
      (∀ a ∈ L.tests, extra a ⊆ L.tests) ∧
      (∀ j, Measurable[L.node S (loc j)] (fun z => g z j)) ∧ L.Represents S C f g := by
  let P : RealBits.Data I Ω J :=
    ⟨f, C, hc, hb, fun j s => (hf j s).mono (S.le _) le_rfl⟩
  obtain ⟨L,hL,hE,hH⟩ := enlargement S extra he (hbase.union (countable_range P.codes.bit))
  have hr : P.codes.present L := Subset.trans subset_union_right hL
  refine ⟨L, P.read L, Subset.trans subset_union_left hL, hE, ?_, P.represents S L hr hH⟩
  exact fun j => P.read_local L S hr (j := j) (hf j)

end Szemeredi.Seeds
