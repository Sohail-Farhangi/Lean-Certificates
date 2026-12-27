module
public import Szemeredi.ArrayDensity

/-!
# Choosing the additional bits at actual times

A sequence of events is one bit. Parent witnesses are chosen separately
at each time, then recorded as sequences in their own parent fields.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open Szemeredi.Seeds.Table

namespace Szemeredi.Seeds

abbrev Obs (I Ω : Type*) [MeasurableSpace Ω] := {X : I → Set Ω // ∀ s, MeasurableSet (X s)}

variable {I Ω U : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

def readBit (s : I) (a : Obs I Ω) (x : Ω) : Bool := by
  classical
  exact decide (x ∈ a.val s)

theorem event_readBit (s : I) (a : Obs I Ω) : event (readBit s) a = a.val s := by
  ext x
  simp [event, readBit]

theorem measurable_readBit (s : I) (a : Obs I Ω) : Measurable (readBit s a) := by
  apply measurable_to_bool
  change MeasurableSet (event (readBit s) a)
  rw [event_readBit]
  exact a.prop s

namespace Faces

variable (S : Faces μ U)

def observations (u : U) : Set (Obs I Ω) :=
  {a | ∀ s, MeasurableSet[S.field u] (a.val s)}

def parents (u : U) : Set (Obs I Ω) :=
  ⋃ i, observations (I := I) S (S.lower u i)

def external (u : U) : Set (Obs I Ω) :=
  ⋃ v ∈ S.outside u, observations (I := I) S v

theorem parents_node (u : U) : S.parents (I := I) u ⊆ S.observations u := by
  intro a ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  exact fun s => S.subset u i _ (hi s)

theorem parents_external (u : U) : S.parents (I := I) u ⊆ S.external u := by
  intro a ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  exact mem_iUnion₂.mpr ⟨_, S.mem u i, hi⟩

theorem measurable_readBit_node {u : U} {a : Obs I Ω} (ha : a ∈ S.observations u)
    (s : I) : Measurable[S.field u] (readBit s a) := by
  have he : MeasurableSet[S.field u] (event (readBit s) a) := by rw [event_readBit]; exact ha s
  let _ : MeasurableSpace Ω := S.field u
  apply measurable_to_bool
  exact he

variable [IsProbabilityMeasure μ]

theorem physical_witness (u : U) (A P : Finset (Obs I Ω)) (q : (P → Bool) → ℚ)
    (D : Finset (Obs I Ω)) (ha : (A : Set (Obs I Ω)) ⊆ S.observations u)
    (hp : (P : Set (Obs I Ω)) ⊆ S.parents u)
    (hd : (D : Set (Obs I Ω)) ⊆ S.external u) :
    ∃ K : Finset (Obs I Ω), (K : Set (Obs I Ω)) ⊆ S.parents u ∧
      ∀ s, |∫ x, score (readBit s) A P q D x ∂μ| ≤ |∫ x, score (readBit s) A P q K x ∂μ| := by
  classical
  let f := fun s => bit (gate (readBit s) A) - table (readBit s) P q
  have hA : ∀ s, MeasurableSet[S.field u] (gate (readBit s) A) := by
    intro s
    refine A.measurableSet_biInter fun a h => ?_
    rw [event_readBit]
    exact ha h s
  have hf : ∀ s, Measurable[S.field u] (f s) := by
    intro s
    have ht : ∀ a ∈ P, Measurable[S.field u] (readBit s a) :=
      fun a h => S.measurable_readBit_node (S.parents_node u (hp h)) s
    exact (measurable_const.indicator (hA s)).sub (@measurable_table _ _ _ (S.field u) P q ht)
  have hi : ∀ s, Integrable (f s) μ := fun s =>
    (integrable_bit (S.le u _ (hA s))).sub (integrable_table _ q (fun i _ => measurable_readBit s i))
  have hD : ∀ (s : I) a, a ∈ D → ∃ v ∈ S.outside u,
      MeasurableSet[S.field v] (event (readBit s) a) := by
    intro s a h
    obtain ⟨v,hv,hx⟩ := mem_iUnion₂.mp (hd h)
    rw [event_readBit]
    exact ⟨v,hv,hx s⟩
  choose R hr hb using fun s =>
    S.parent_rectangle (hf s) (hi s) D (event (readBit s)) (hD s)
  let a : Fin (S.dim u) → Obs I Ω := fun i =>
    ⟨fun s => R s i, fun s => S.le _ _ (hr s i)⟩
  let K := Finset.univ.image a
  refine ⟨K, ?_, ?_⟩
  · intro b h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact mem_iUnion.mpr ⟨i,fun s => hr s i⟩
  intro s
  have hg : ∀ E : Finset (Obs I Ω), MeasurableSet (gate (readBit s) E) := fun E =>
    E.measurableSet_biInter fun b _ => (measurable_readBit s b) (measurableSet_singleton true)
  have he : gate (readBit s) K = ⋂ i, R s i := by
    ext x
    simp [gate,K,event_readBit,a]
  rw [score, score, integral_indicator (hg D), integral_indicator (hg K),he]
  exact hb s

end Faces
end Szemeredi.Seeds
