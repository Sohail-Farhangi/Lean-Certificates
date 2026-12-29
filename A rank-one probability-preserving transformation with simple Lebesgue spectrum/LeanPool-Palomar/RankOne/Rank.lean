module

public import RankOne.Windows

/-!
# Rank one and nonatomicity

The definition of IsRankOne uses forward images of the base and a
single sequence of towers for all measurable sets. Vanishing widths
and remainders also split every positive measurable set into pieces
of strictly smaller measure.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal

open scoped symmDiff

/-- The same sequence of towers must approximate every measurable set.
The levels are actual forward images and are pairwise disjoint as sets. -/
def IsRankOne {Y : Type} [MeasurableSpace Y] (T : Y → Y) (μ : Measure Y) : Prop :=
  ∃ (h : ℕ → ℕ) (B : ℕ → Set Y),
    Tendsto h atTop atTop ∧
    (∀ n, 0 < h n ∧ MeasurableSet (B n) ∧ 0 < μ (B n)) ∧
    (∀ n, Pairwise (fun i j : Fin (h n) ↦
      Disjoint (T^[i.val] '' B n) (T^[j.val] '' B n))) ∧
    Tendsto (fun n ↦ μ.real (⋃ i : Fin (h n), T^[i.val] '' B n)) atTop (𝓝 1) ∧
    ∀ D : Set Y, MeasurableSet D → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∃ J : Finset (Fin (h n)),
        μ.real (D ∆ (⋃ i ∈ J, T^[i.val] '' B n)) < ε

/-- Nonatomicity in its splitting formulation. -/
def Atomless {Y : Type} [MeasurableSpace Y] (μ : Measure Y) : Prop :=
  ∀ D : Set Y, MeasurableSet D → 0 < μ D →
    ∃ E : Set Y, MeasurableSet E ∧ E ⊆ D ∧ 0 < μ E ∧ μ E < μ D

namespace Recipe

lemma heights (R : Recipe) : Tendsto R.h atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun n ↦ by have := R.height n; change n ≤ _; omega) tendsto_id

namespace Realization
variable {R : Recipe} (S : R.Realization)

theorem exhaustive : Tendsto (fun n ↦ S.μ.real (R.tower n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n ↦ 1-rate n) atTop (𝓝 1) := by simpa using (rate_zero.const_sub 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n ↦ by rw [S.size,S.width_mark]; exact S.large n) (fun n ↦ measureReal_le_one)

theorem rank_one : IsRankOne move S.μ := by
  refine ⟨R.h,fun n ↦ R.level n 0,R.heights,?_,?_,?_,?_⟩
  · intro n
    refine ⟨R.hpos n,R.level_meas _ _,pos_iff_ne_zero.mpr fun he ↦ ?_⟩
    exact (S.width_pos n).ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr he)
  · intro n
    simp only [R.level_iter]
    exact R.floors_disjoint n
  · simp only [R.level_iter]
    exact S.exhaustive
  · intro D hD ε hε
    simp only [R.level_iter]
    exact S.approximate hD hε

theorem width_zero : Tendsto S.width atTop (𝓝 0) := by
  have ht : Tendsto (fun n ↦ (R.h n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp R.heights)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun n ↦ (S.width_pos n).le
  · intro n
    change S.width n ≤ (R.h n:ℝ)⁻¹
    rw [← one_div,le_div_iff₀ (by exact_mod_cast R.hpos n),mul_comm,← S.size]
    exact measureReal_le_one

theorem atomless : Atomless S.μ := by
  intro D hD hp
  have hd : 0 < S.μ.real D := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  obtain ⟨n,h1,h2⟩ := ((S.width_zero.eventually (gt_mem_nhds hd)).and
    (rate_zero.eventually (gt_mem_nhds hd))).exists
  have hi : ∃ i, 0 < S.μ (D ∩ R.floorSet n i) := by
    by_contra! he
    have hn : S.μ (D ∩ R.tower n) = 0 := by
      rw [tower,Set.inter_iUnion]
      exact measure_iUnion_null fun i ↦ nonpos_iff_eq_zero.mp (he i)
    have hs : D ⊆ D ∩ R.tower n ∪ (R.tower n)ᶜ := by
      intro x hx
      by_cases h : x ∈ R.tower n
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr h
    have hm := (measureReal_mono (μ:=S.μ) hs).trans (measureReal_union_le _ _)
    rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hn,zero_add] at hm
    exact h2.not_ge (hm.trans (S.uncovered n))
  obtain ⟨i,hi⟩ := hi
  refine ⟨_,hD.inter (R.level_meas _ _),inter_subset_left,hi,?_⟩
  apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply lt_of_le_of_lt (measureReal_mono inter_subset_right)
  rwa [S.level_width]

theorem nullSingleton : NullSingletonClass S.μ := by
  constructor
  intro x
  by_contra h
  obtain ⟨E,_,he,hp,hl⟩ :=
    S.atomless {x} (measurableSet_singleton _) (pos_iff_ne_zero.mpr h)
  obtain ⟨y,hy⟩ := nonempty_of_measure_ne_zero hp.ne'
  have hxy : y = x := he hy
  subst y
  exact hl.not_ge (measure_mono (singleton_subset_iff.mpr hy))

end Realization
end Recipe
end RankOne
