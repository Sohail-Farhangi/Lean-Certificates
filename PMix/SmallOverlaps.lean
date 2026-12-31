module

public import PMix.OverlapCover
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Compact-core localization for whole overlaps of small diameter

The horizontal variable may be cut as finely as desired before this lemma
is applied. In the vertical variable the separation hypothesis is on the
whole overlap; no arbitrary measurable subset is tested.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
namespace PMix

variable {X : Type*} [MeasurableSpace X] [MetricSpace X]
  {m : Measure X} [IsFiniteMeasure m] {d : ℕ → X → ℝ}
  {ε η : ℝ} {E : Set X}

/-- Cells outside a small collar which account for every sufficiently
small displacement not due to an exact alignment. -/
def SmallOverlaps (m : Measure X) (E : Set X) (d : ℕ → X → ℝ) (ε η : ℝ) : Prop :=
  ∀ c b : ℝ, 0 < c → 0 < b → ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop,
    ∃ (C : Set X) (s : Finset ℕ) (F : ℕ → Set X),
      m.real C ≤ c ∧ PairwiseDisjoint (↑s) F ∧
      (∀ i ∈ s, MeasurableSet (F i)) ∧
      (∀ i ∈ s, ∀ x ∈ F i, ∀ y ∈ F i, dist x y < b) ∧
      (∀ i ∈ s, Escapes m d ε η (F i)) ∧
      ∀ x ∈ Eᶜ, x ∉ C → d a x < r → ∃ i ∈ s, x ∈ F i

theorem SmallOverlaps.cover (h : SmallOverlaps m E d ε η)
    (hd : ∀ a, Measurable (d a)) : OverlapCover m E d ε η := by
  classical
  intro K U hk hke hu hku c hc
  obtain ⟨b,hb,hsub⟩ := hk.exists_thickening_subset_open hu hku
  obtain ⟨r,hr,ht⟩ := h c b hc hb
  refine ⟨r,hr,?_⟩
  filter_upwards [ht] with a ha
  obtain ⟨C,s,F,hc',hp,hm,hdist,he,hcover⟩ := ha
  let t := s.filter fun i ↦ (F i ∩ K).Nonempty
  have hts : ∀ i ∈ t, i ∈ s := fun _ hi ↦ (Finset.mem_filter.mp hi).1
  let V := ⋃ i ∈ t, F i
  refine ⟨V, ?_, Escapes.finite_union t hd (fun i hi ↦ hm i (hts i hi))
    (fun i hi j hj hij ↦ hp (hts i hi) (hts j hj) hij) (fun i hi ↦ he i (hts i hi)), ?_⟩
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨y,hy,hyK⟩ := (Finset.mem_filter.mp hi).2
    exact hsub (Metric.mem_thickening_iff.mpr ⟨y,hyK,hdist i (hts i hi) x hx y hy⟩)
  · have hle : K ⊆ (V ∪ C) ∪ (K ∩ {x | r ≤ d a x}) := by
      intro x hx
      by_cases hxc : x ∈ C
      · exact .inl (.inr hxc)
      rcases lt_or_ge (d a x) r with hxr | hxr
      · obtain ⟨i,hi,hxi⟩ := hcover x (hke hx) hxc hxr
        exact .inl (.inl (mem_iUnion₂.mpr
          ⟨i,Finset.mem_filter.mpr ⟨hi,x,hxi,hx⟩,hxi⟩))
      exact .inr ⟨hx,hxr⟩
    exact (measureReal_mono hle).trans ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add le_rfl hc')) le_rfl))

end PMix
