module

public import PCoeff.Avoid

/-! # Pair estimates control the discarded gap -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

variable {E : ℕ → Set X} {a d e r : ℝ}

omit [IsProbabilityMeasure μ] in
theorem union_bound {ι : Type*} (s : Finset ι) (F : ι → Set X)
    (h : ∀ i ∈ s, μ.real (F i) ≤ d) : μ.real (⋃ i ∈ s, F i) ≤ s.card * d := by
  refine (measureReal_biUnion_finset_le s F).trans ?_
  simpa using Finset.sum_le_sum h

theorem missed (hE : ∀ i, MeasurableSet (E i)) (hd : 0 ≤ d)
    (hp : ∀ i j, i < j → μ.real (E i ∩ E j) ≤ d)
    (i m : ℕ) :
    0 ≤ μ.real (avoid E (i-m) ∩ E i) - (μ.real (avoid E i) - μ.real (avoid E (i+1))) ∧
    μ.real (avoid E (i-m) ∩ E i) - (μ.real (avoid E i) - μ.real (avoid E (i+1))) ≤ m * d := by
  have hsub : avoid E i ∩ E i ⊆ avoid E (i-m) ∩ E i :=
    fun _ h ↦ ⟨fun j hj ↦ h.1 j (by omega),h.2⟩
  rw [decrement μ hE,← measureReal_sdiff hsub ((avoid_meas hE _).inter (hE i))]
  refine ⟨measureReal_nonneg,?_⟩
  let s := Finset.Ico (i-m) i
  have h : (avoid E (i-m) ∩ E i) \ (avoid E i ∩ E i) ⊆ ⋃ j ∈ s, E j ∩ E i := by
    rintro x ⟨⟨hx,hi⟩,hn⟩
    have h' : ¬ ∀ j < i, x ∉ E j := fun H ↦ hn ⟨H,hi⟩
    push Not at h'
    obtain ⟨j,hj,hxj⟩ := h'
    have hji : i-m ≤ j := le_of_not_gt (fun hlt ↦ hx j hlt hxj)
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_Ico.mpr ⟨hji,hj⟩,hxj,hi⟩
  refine (measureReal_mono h (measure_ne_top μ _)).trans ((union_bound s (fun j ↦ E j ∩ E i)
    (fun j hj ↦ hp j i (Finset.mem_Ico.mp hj).2)).trans ?_)
  apply mul_le_mul_of_nonneg_right _ hd
  exact_mod_cast (show s.card ≤ m by simp only [s,Nat.card_Ico]; omega)

theorem avoid_estimate (hE : ∀ i, MeasurableSet (E i))
    (hr : r ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hs : ∀ i, μ.real (E i) ≤ a)
    (hp : ∀ i j, i < j → μ.real (E i ∩ E j) ≤ d)
    (m : ℕ) (hf : ∀ i, |μ.real (avoid E (i-m) ∩ E i) -
      μ.real (avoid E (i-m))*(1-r)| ≤ e) (n : ℕ) :
    |μ.real (avoid E n) - r^n| ≤ n * (e + m*d + m*a*(1-r)) := by
  refine estimate (s := fun i ↦ μ.real (avoid E i)) (by simp) hr ha ?_ m d _
    (fun i ↦ missed hE hd hp i m) hf n
  intro i
  rw [decrement μ hE]
  exact ⟨measureReal_nonneg,(measureReal_mono inter_subset_right).trans (hs i)⟩

end Rare
end PMix.Fixed
