module

public import PMix.Bisection
public import PMix.CorrAdd
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Near returns on the original interval

We need estimates for Borel tests whose boundaries may have positive measure.
For such a test first extract a compact subset, then an open superset.
The near-return error is charged only to the two small remainders.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace PMix

def nearSet (T : ℝ → ℝ) (n : ℕ) (r : ℝ) := {x | dist (T^[n] x) x ≤ r}

def nearMass (T : ℝ → ℝ) (q : ℕ → ℕ) (δ : ℕ → ℝ) (A : Set ℝ) (j : ℕ) :=
  μ.real (A ∩ nearSet T (q j) (δ j))

variable {T : ℝ → ℝ} {q : ℕ → ℕ} {δ : ℕ → ℝ} {A B : Set ℝ}

theorem nearSet_measurable (hT : Measurable T) (n : ℕ) (r : ℝ) :
    MeasurableSet (nearSet T n r) :=
  measurableSet_le ((hT.iterate n).dist measurable_id) measurable_const

theorem nearMass_union (hT : Measurable T) (q : ℕ → ℕ) (δ : ℕ → ℝ)
    (hB : MeasurableSet B) (hd : Disjoint A B) :
    nearMass T q δ (A ∪ B) = nearMass T q δ A + nearMass T q δ B := by
  funext j
  unfold nearMass
  rw [union_inter_distrib_right, Pi.add_apply]
  exact measureReal_union (hd.mono inter_subset_left inter_subset_left)
    (hB.inter (nearSet_measurable hT _ _))

theorem nearMass_below (T : ℝ → ℝ) (q : ℕ → ℕ) (δ : ℕ → ℝ) (A : Set ℝ) :
    IsBoundedUnder (· ≥ ·) atTop (nearMass T q δ A) :=
  isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) (.of_forall fun _ ↦ measureReal_nonneg)

theorem nearMass_above (T : ℝ → ℝ) (q : ℕ → ℕ) (δ : ℕ → ℝ) (A : Set ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (nearMass T q δ A) :=
  isBoundedUnder_of_eventually_le (a := μ.real A)
    (.of_forall fun _ ↦ measureReal_mono inter_subset_left)

theorem nearMass_le_corr (hT : MeasurePreserving T μ μ) (q : ℕ → ℕ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hA : MeasurableSet A) {e : ℝ} (he : 0 < e) :
    ∀ᶠ j in atTop, nearMass T q δ A j < corr T A A (q j) + e := by
  have he' : ENNReal.ofReal (e / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos he)).ne'
  obtain ⟨K, hKA, hK, hsmall⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ _) he'
  obtain ⟨U, hAU, hU, _, htiny⟩ := hA.exists_isOpen_sdiff_lt (measure_ne_top μ _) he'
  obtain ⟨r, hr, hrU⟩ := hK.exists_thickening_subset_open hU (hKA.trans hAU)
  have err {D : Set ℝ} (h : μ D < ENNReal.ofReal (e / 2)) : μ.real D < e / 2 := by
    have h' := (ENNReal.toReal_lt_toReal (measure_ne_top μ D) ENNReal.ofReal_ne_top).mpr h
    rwa [ENNReal.toReal_ofReal (half_pos he).le] at h'
  filter_upwards [hδ.eventually (gt_mem_nhds hr)] with j hj
  have hi : A ∩ nearSet T (q j) (δ j) ⊆
      (A ∩ T^[q j] ⁻¹' A) ∪ ((A \ K) ∪ T^[q j] ⁻¹' (U \ A)) := by
    rintro x ⟨hx, hnear⟩
    by_cases hy : T^[q j] x ∈ A
    · exact .inl ⟨hx, hy⟩
    by_cases hKx : x ∈ K
    · have hd : dist (T^[q j] x) x < r := lt_of_le_of_lt hnear hj
      exact .inr (.inr ⟨hrU (Metric.mem_thickening_iff.mpr ⟨x, hKx, hd⟩), hy⟩)
    exact .inr (.inl ⟨hx, hKx⟩)
  have hb := (measureReal_mono (μ := μ) hi).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [(hT.iterate (q j)).measureReal_preimage (hU.measurableSet.diff hA).nullMeasurableSet] at hb
  exact hb.trans_lt (add_lt_add_right (by linarith [err hsmall, err htiny]) _)

end PMix
