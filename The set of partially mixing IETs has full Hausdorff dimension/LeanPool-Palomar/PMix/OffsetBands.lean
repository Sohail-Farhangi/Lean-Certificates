module

public import PMix.OffsetBand

/-! # Pooling the physical occurrence bands of a label

The word is recorded by its successive prefixes. Only containment of each
occurrence in the expanded rectangle and pairwise separation are needed.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace PMix.Offset

variable {P : Constants} {S r b w : ℝ}

/-- Occurrences at a fixed depth. The key j lists occurrences within
one label; different labels can reuse the same keys. -/
structure Bands (C : Column P S r) where
  keys : Fin P.d → Finset ℕ
  count : ∀ i, C.N i = ((keys i).card : ℝ)
  start : Fin P.d → ℕ → ℝ
  low : ∀ i, ∀ j ∈ keys i, 0 ≤ start i j
  high : ∀ i, ∀ j ∈ keys i, start i j + C.height i ≤ S * r
  unique : ∀ i, ∀ j ∈ keys i, ∀ k, ∀ l ∈ keys k, ∀ z : ℝ,
    z - start i j ∈ Ioo 0 (C.height i) → z - start k l ∈ Ioo 0 (C.height k) →
    i = k ∧ j = l

namespace Bands
variable {C : Column P S r} (H : Bands C) {X : Type*} {u : X → ℝ}

def coord (u : X → ℝ) (i : Fin P.d) (j : ℕ) : X → ℝ := localHeight S (H.start i j) ∘ u

def band (u : X → ℝ) (b : ℝ) (i : Fin P.d) (j : ℕ) :=
  H.coord u i j ⁻¹' window (C.height i) (S*b)

def pooled (u : X → ℝ) (b : ℝ) (i : Fin P.d) := ⋃ j ∈ H.keys i, H.band u b i j

def level (u : X → ℝ) (b : ℝ) (i : Fin P.d) (x : X) :=
  ∑ j ∈ H.keys i, (H.band u b i j).indicator (H.coord u i j) x

theorem separated {i k : Fin P.d} {j l : ℕ} (hj : j ∈ H.keys i) (hl : l ∈ H.keys k)
    {x : X} (hx : x ∈ H.band u b i j) (hy : x ∈ H.band u b k l) : i = k ∧ j = l :=
  H.unique i j hj k l hl (S * u x) (window_mem.mp hx).1 (window_mem.mp hy).1

theorem disjoint (u : X → ℝ) (b : ℝ) (i : Fin P.d) :
    PairwiseDisjoint (↑(H.keys i)) (H.band u b i) :=
  fun _ hj _ hl h ↦ disjoint_left.mpr fun _ hx hy ↦ h (H.separated hj hl hx hy).2

theorem disjoint_pooled (u : X → ℝ) (b : ℝ) :
    PairwiseDisjoint (↑(Finset.univ : Finset (Fin P.d))) (H.pooled u b) := by
  intro i _ k _ h
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨l,hl,hy⟩ := mem_iUnion₂.mp hy
  exact h (H.separated hj hl hx hy).1

variable [MeasurableSpace X]

theorem coord_measurable (hu : Measurable u) (i : Fin P.d) (j : ℕ) :
    Measurable (H.coord u i j) :=
  (measurable_localHeight _ _).comp hu

theorem band_measurable (hu : Measurable u) (b : ℝ) (i : Fin P.d) (j : ℕ) :
    MeasurableSet (H.band u b i j) :=
  (window_measurable _ _).preimage (H.coord_measurable hu i j)

theorem pooled_measurable (hu : Measurable u) (b : ℝ) (i : Fin P.d) :
    MeasurableSet (H.pooled u b i) :=
  (H.keys i).measurableSet_biUnion fun j _ ↦ H.band_measurable hu b i j

theorem level_measurable (hu : Measurable u) (b : ℝ) (i : Fin P.d) :
    Measurable (H.level u b i) :=
  Finset.measurable_fun_sum _ fun j _ ↦
    (H.coord_measurable hu i j).indicator (H.band_measurable hu b i j)

omit [MeasurableSpace X] in
theorem level_eq {i : Fin P.d} {j : ℕ} (hj : j ∈ H.keys i)
    {x : X} (hx : x ∈ H.band u b i j) : H.level u b i x = H.coord u i j x := by
  unfold level
  rw [Finset.sum_eq_single_of_mem j hj, indicator_of_mem hx]
  intro l hl hlj
  exact indicator_of_notMem (fun hy ↦ hlj (H.separated hl hj hy hx).2) _

theorem pooled_cover (ν : Measure X) (hu : Measurable u) (b : ℝ) :
    ∑ i, ν.restrict (H.pooled u b i) ≤ ν := by
  apply Measure.le_iff.mpr
  intro Z hZ
  have hdis : PairwiseDisjoint (↑(Finset.univ : Finset (Fin P.d)))
      (fun i ↦ Z ∩ H.pooled u b i) := by
    intro i hi k hk h
    exact (H.disjoint_pooled u b hi hk h).mono inter_subset_right inter_subset_right
  simp only [Measure.finsetSum_apply, Measure.restrict_apply hZ]
  rw [← measure_biUnion_finset hdis (fun i _ ↦ hZ.inter (H.pooled_measurable hu b i))]
  exact measure_mono (iUnion₂_subset fun i _ ↦ inter_subset_left)

end Bands
end PMix.Offset
