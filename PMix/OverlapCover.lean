module

public import PMix.PositiveSlice
public import Mathlib.MeasureTheory.Measure.Regular

/-! # Localizing the separation estimate by compact approximation

Instead of selecting a density point in one vertical section, select all
the small whole overlaps that meet a compact core of a positive-area set.
They lie inside an open approximation. Once frozen there are only finitely
many, so the time they need to separate may depend on every one of them.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace PMix

variable {X : Type*} [MeasurableSpace X]
  {m : Measure X} [IsFiniteMeasure m] {d : ℕ → X → ℝ}
  {ε η : ℝ} {U K Q E : Set X}

def Escapes (m : Measure X) (d : ℕ → X → ℝ) (ε η : ℝ) (U : Set X) : Prop :=
  ∀ᶠ k in atTop, η * m.real U ≤ m.real (U ∩ {x | ε ≤ d k x})

theorem Escapes.finite_union {ι : Type*} (s : Finset ι) {F : ι → Set X}
    (hd : ∀ k, Measurable (d k))
    (hf : ∀ i ∈ s, MeasurableSet (F i)) (hdis : PairwiseDisjoint (↑s) F)
    (he : ∀ i ∈ s, Escapes m d ε η (F i)) :
    Escapes m d ε η (⋃ i ∈ s, F i) := by
  have hu : ∀ᶠ k in atTop, ∀ i ∈ s, η * m.real (F i) ≤ m.real (F i ∩ {x | ε ≤ d k x}) :=
    (eventually_all_finset s).mpr he
  filter_upwards [hu] with k hk
  have hme : MeasurableSet {x | ε ≤ d k x} := measurableSet_le measurable_const (hd k)
  have hp : PairwiseDisjoint (↑s) (fun i ↦ F i ∩ {x | ε ≤ d k x}) := by
    intro i hi j hj hij
    exact (hdis hi hj hij).mono inter_subset_left inter_subset_left
  simp only [iUnion_inter]
  rw [measureReal_biUnion_finset hdis hf, measureReal_biUnion_finset hp
    (fun i hi ↦ (hf i hi).inter hme), Finset.mul_sum]
  exact Finset.sum_le_sum hk

theorem Escapes.transfer (hu : Escapes m d ε η U)
    (hsub : U ⊆ K) (h : m.real (K \ Q) < η * m.real U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, δ ≤ m.real (Q ∩ {x | ε ≤ d k x}) := by
  refine ⟨η * m.real U - m.real (K \ Q),sub_pos.mpr h,?_⟩
  filter_upwards [hu] with k hk
  have hle : U ∩ {x | ε ≤ d k x} ⊆ (Q ∩ {x | ε ≤ d k x}) ∪ (K \ Q) := by
    rintro x ⟨hx,hy⟩
    by_cases hz : x ∈ Q
    · exact .inl ⟨hz,hy⟩
    exact .inr ⟨hsub hx,hz⟩
  exact sub_le_iff_le_add.mpr (hk.trans
    ((measureReal_mono hle).trans (measureReal_union_le _ _)))

variable [MetricSpace X] [BorelSpace X] [m.InnerRegularCompactLTTop] [m.OuterRegular]

/-- At every sufficiently late stage, small-displacement points off the
alignment set are covered by escaping overlaps, up to a thin collar. -/
def OverlapCover (m : Measure X) (E : Set X) (d : ℕ → X → ℝ) (ε η : ℝ) : Prop :=
  ∀ K U : Set X, IsCompact K → K ⊆ Eᶜ → IsOpen U → K ⊆ U →
    ∀ c : ℝ, 0 < c → ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop,
      ∃ V : Set X, V ⊆ U ∧ Escapes m d ε η V ∧
        m.real K ≤ m.real V + c + m.real (K ∩ {x | r ≤ d a x})

theorem OverlapCover.persistent (h : OverlapCover m E d ε η)
    (hε : 0 < ε) (hη : 0 < η) : PersistentEscape m E d := by
  intro Q hQ hqe hq
  let c := m.real Q / 8
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨K,hK,hcpt,herr⟩ := hQ.exists_isCompact_sdiff_lt (measure_ne_top m _)
    (ENNReal.ofReal_pos.mpr hc).ne'
  obtain ⟨U,hU,ho,_,herr'⟩ := hQ.exists_isOpen_sdiff_lt (measure_ne_top m _)
    (ENNReal.ofReal_pos.mpr (mul_pos hη hc)).ne'
  have h₁ : m.real Q - m.real K < c :=
    (le_measureReal_sdiff (measure_ne_top m K)).trans_lt
      ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp herr)
  have h₂ : m.real (U \ Q) < η * c :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp herr'
  obtain ⟨r,hr,hv⟩ := h K U hcpt (hK.trans hqe) ho (hK.trans hU) c hc
  by_cases hb : ∀ᶠ a in atTop, c ≤ m.real (Q ∩ {x | r ≤ d a x})
  · exact ⟨r,c,hr,hc,hb⟩
  obtain ⟨a,ha,⟨V,hV,he,hv'⟩⟩ := ((not_eventually.mp hb).and_eventually hv).exists
  have h₃ : m.real (K ∩ {x | r ≤ d a x}) < c :=
    (measureReal_mono (inter_subset_inter hK subset_rfl)).trans_lt (lt_of_not_ge ha)
  have h₄ : c ≤ m.real V := by
    dsimp [c] at h₁ h₃ hv' ⊢
    linarith only [h₁,h₃,hv',hq]
  obtain ⟨δ,hδ,hk⟩ := he.transfer hV (h₂.trans_le (mul_le_mul_of_nonneg_left h₄ hη.le))
  exact ⟨ε,δ,hε,hδ,hk⟩

end PMix
