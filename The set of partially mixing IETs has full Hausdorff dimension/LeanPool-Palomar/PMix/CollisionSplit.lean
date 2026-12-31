module

public import PMix.CollisionMass

/-! # A low collision probability supplies separated offsets in a common cell -/
@[expose] public section
noncomputable section
namespace PMix.Isolation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ}

theorem concentrated {s : Set X} {r : ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, |f x-f y| ≤ r) : m.real s * m.real s ≤ mass m f r := by
  rw [← measureReal_prod_prod]
  exact measureReal_mono (show s ×ˢ s ⊆ close f r from fun p hp ↦ h _ hp.1 _ hp.2)

variable {ι : Type*} [Fintype ι]

theorem separated {s : Set X} {r γ : ℝ}
    (hγ : 0 < γ) (h : mass m f r < γ * γ)
    (large : Fintype.card ι * γ ≤ m.real s) {E : ι → Set X}
    (hc : s ⊆ ⋃ i, E i) [Nonempty ι] :
    ∃ i, ∃ x ∈ s ∩ E i, ∃ y ∈ s ∩ E i, r < |f x - f y| := by
  by_contra! hn
  have hu (i) : m.real (s ∩ E i) < γ := by
    have hh := (concentrated (m := m) (s := s ∩ E i) (hn i)).trans_lt h
    by_contra! hg
    exact hh.not_ge (mul_self_le_mul_self hγ.le hg)
  have hsub : s ⊆ ⋃ i ∈ Finset.univ, s ∩ E i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ i,hx,hi⟩
  have he := (measureReal_mono (μ := m) hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)
  have ht := he.trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ ↦ hu i))
  exact large.not_gt (by simpa using ht)

end PMix.Isolation
