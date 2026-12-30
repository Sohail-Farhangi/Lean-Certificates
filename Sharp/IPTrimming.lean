module

public import Sharp.IPSums
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Uniformity by removing a summable set of bad endpoints -/

@[expose] public section

noncomputable section
open MeasureTheory Finset

namespace Sharp

open scoped ENNReal

namespace Paper

theorem FS_card {r : ℕ} (x : Fin r → ℕ) : #(FS x) ≤ 2^r := by
  apply card_image_le.trans
  exact (card_filter_le _ _).trans (by simp)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- No invariance or polynomial hypothesis is required for the trimming argument.
The input is a return map for every subevent and every IP₀ set.
The constant in the conclusion depends on A but not on the IP₀ set. -/
theorem uniform_by_trimming (T : ℕ → X → X) (hT : ∀ n, Measurable (T n))
    {A : Set X} (hA : MeasurableSet A) (ha : 0 < μ A)
    (hr : ∀ D : Set X, D ⊆ A → MeasurableSet D → 0 < μ D →
      ∀ B : Set ℕ, IP₀ B → ∃ n ∈ B, 0 < μ (D ∩ T n ⁻¹' D)) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : Set ℕ, increasingIP₀ B →
      ∃ n ∈ B, c < μ.real (A ∩ T n ⁻¹' A) := by
  by_contra! hbad
  obtain ⟨δ,hδ,hsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable ha.ne'
    (fun n : ℕ => (2:ℝ≥0∞)^n) (fun _ => by finiteness)
  let E (n : ℕ) := A ∩ T n ⁻¹' A
  have small (r : ℕ) : ∃ x : Fin r → ℕ, (∀ i, 0 < x i) ∧
      ∀ n ∈ FS x, μ (E n) ≤ (δ r : ℝ≥0∞) := by
    obtain ⟨B,hB,hc⟩ := hbad (↑(δ r)) (by exact_mod_cast hδ r)
    obtain ⟨x,hx,_,hh⟩ := hB r
    refine ⟨x,hx,fun n hn => ?_⟩
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp
    rw [ENNReal.coe_toReal]
    exact hc n (hh _ hn)
  choose x hx hh using small
  let U (r) := ⋃ n ∈ FS (x r), E n
  have hm : MeasurableSet (⋃ r, U r) := MeasurableSet.iUnion fun r =>
    (FS (x r)).finite_toSet.measurableSet_biUnion (fun n _ => hA.inter (hT n hA))
  have hcost (r) : μ (U r) ≤ 2^r * δ r := by
    refine (measure_biUnion_finset_le (FS (x r)) E).trans
      ((sum_le_sum (hh r)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast FS_card (x r)) _
  have hlt : μ (⋃ r, U r) < μ A :=
    (measure_iUnion_le U).trans_lt ((ENNReal.tsum_le_tsum hcost).trans_lt hsum)
  let B : Set ℕ := ⋃ r, (↑(FS (x r)) : Set ℕ)
  have hb : IP₀ B := fun r => ⟨x r,hx r,fun n hn => Set.mem_iUnion.mpr ⟨r,hn⟩⟩
  have hp : 0 < μ (A \ ⋃ r, U r) :=
    (tsub_pos_of_lt hlt).trans_le le_measure_sdiff
  obtain ⟨n,hn,hpos⟩ := hr _ Set.sdiff_subset (hA.diff hm) hp B hb
  obtain ⟨r,hn'⟩ := Set.mem_iUnion.mp hn
  obtain ⟨z,hz,hz'⟩ := nonempty_of_measure_ne_zero hpos.ne'
  exact hz.2 (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion₂.mpr ⟨n,hn',hz.1,hz'.1⟩⟩)

end Paper

end Sharp
