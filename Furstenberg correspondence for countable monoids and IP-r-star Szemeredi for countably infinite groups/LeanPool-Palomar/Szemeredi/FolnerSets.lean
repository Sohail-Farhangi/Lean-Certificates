module
public import Szemeredi.Reiter
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # From Reiter weights to left Følner sets by level sets -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction Classical
namespace Szemeredi.Amenable.Folner
open Reiter

variable {G : Type*} [Group G]

def moved (s : G) (F : Finset G) := F.image (s * ·)
def boundary (s : G) (F : Finset G) := moved s F \ F

theorem moved_card (s : G) (F : Finset G) : (moved s F).card = F.card :=
  Finset.card_image_of_injective _ (mul_right_injective s)

theorem reverse_card (s : G) (F : Finset G) :
    (F \ moved s F).card = (boundary s F).card := by
  rw [boundary,Finset.card_sdiff,Finset.card_sdiff,Finset.inter_comm,moved_card]

def level (p : Weight G) (t : ℝ) : Finset G :=
  p.support.filter (fun x => t ∈ Set.Ico 0 (p.w x))

omit [Group G] in
theorem mem_level (p : Weight G) (t : ℝ) (x : G) :
    x ∈ level p t ↔ t ∈ Set.Ico 0 (p.w x) := by
  rw [level,Finset.mem_filter,and_iff_right_iff_imp]
  intro ht
  by_contra h
  exact ht.2.not_ge ((p.outside x h).le.trans ht.1)

omit [Group G] in
theorem level_count (p : Weight G) (t : ℝ) : ((level p t).card : ℝ) =
    ∑ x ∈ p.support, (Set.Ico 0 (p.w x)).indicator (1 : ℝ → ℝ) t := by
  simp only [Set.indicator_apply,Pi.one_apply,Finset.sum_boole,level]

theorem boundary_count (p : Weight G) (s : G) (t : ℝ) : ((boundary s (level p t)).card : ℝ) =
    ∑ x ∈ p.support, (Set.Ico (p.w (s*x)) (p.w x)).indicator (1 : ℝ → ℝ) t := by
  let F := p.support.filter (fun x => t ∈ Set.Ico (p.w (s*x)) (p.w x))
  have he : boundary s (level p t) = moved s F := by
    ext y
    constructor
    · intro hy
      obtain ⟨hh,hn⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨h₁,le_of_not_gt fun h => hn ((mem_level _ _ _).mpr ⟨h₂.1,h⟩),h₂.2⟩,rfl⟩
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      have hh := (Finset.mem_filter.mp hx).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _
        ((mem_level _ _ _).mpr ⟨(p.nonneg _).trans hh.1,hh.2⟩),
        fun h => hh.1.not_gt ((mem_level _ _ _).mp h).2⟩
  rw [he,moved_card]
  simp only [F,Set.indicator_apply,Pi.one_apply,Finset.sum_boole]

theorem interval_integrable (a b : ℝ) :
    Integrable ((Set.Ico a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (C := (1:ℝ)) measure_Ico_lt_top.ne)

omit [Group G] in
theorem level_integrable (p : Weight G) : Integrable (fun t => ((level p t).card : ℝ)) := by
  simp_rw [level_count]
  exact integrable_finsetSum _ fun _ _ => interval_integrable _ _

theorem boundary_integrable (p : Weight G) (s : G) :
    Integrable (fun t => ((boundary s (level p t)).card : ℝ)) := by
  simp_rw [boundary_count]
  exact integrable_finsetSum _ fun _ _ => interval_integrable _ _

omit [Group G] in
theorem level_integral (p : Weight G) : (∫ t, ((level p t).card : ℝ)) = 1 := by
  simp_rw [level_count]
  rw [integral_finsetSum _ (fun _ _ => interval_integrable _ _),← p.total]
  exact Finset.sum_congr rfl fun x _ => by
    rw [integral_indicator_one measurableSet_Ico,Real.volume_real_Ico,sub_zero,
      max_eq_left (p.nonneg x)]

theorem boundary_integral (p : Weight G) (s : G) :
    (∫ t, ((boundary s (level p t)).card : ℝ)) ≤ p.error s := by
  simp_rw [boundary_count]
  rw [integral_finsetSum _ (fun _ _ => interval_integrable _ _)]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (show p.support.image (s * ·) ⊆ p.window s from Finset.subset_union_right)
    (f := fun x => |p.push s x - p.w x|) (fun _ _ _ => abs_nonneg _))
  rw [Finset.sum_image (mul_right_injective s).injOn]
  refine Finset.sum_le_sum fun x hx => ?_
  have hp : p.push s (s*x) = p.w x := by
    simp [Weight.push,hx]
  rw [integral_indicator_one measurableSet_Ico,Real.volume_real_Ico,hp]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem finite_of_weight (K : Finset G) (p : Weight G) {ε : ℝ}
    (he : ∑ s ∈ K, p.error s < ε) :
    ∃ F : Finset G, F.Nonempty ∧ ∀ s ∈ K, ((boundary s F).card : ℝ) / F.card < ε := by
  by_contra h
  have hc (t : ℝ) : ε * ((level p t).card : ℝ) ≤
      ∑ s ∈ K, ((boundary s (level p t)).card : ℝ) := by
    by_cases ht : (level p t).Nonempty
    · obtain ⟨s,hs,hh⟩ := not_forall₂.mp (show ¬ ∀ s ∈ K,
          ((boundary s (level p t)).card : ℝ) / (level p t).card < ε from
          fun h' => h ⟨_,ht,h'⟩)
      have ht' : 0 < ((level p t).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
      exact ((le_div_iff₀ ht').mp (le_of_not_gt hh)).trans
        (Finset.single_le_sum (f := fun s => ((boundary s (level p t)).card : ℝ))
          (fun _ _ => Nat.cast_nonneg _) hs)
    rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.card_empty,Nat.cast_zero,mul_zero]
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hh := integral_mono ((level_integrable p).const_mul ε)
    (integrable_finsetSum K fun s _ => boundary_integrable p s) hc
  rw [integral_const_mul,level_integral,mul_one,integral_finsetSum _ (fun s _ => boundary_integrable p s)] at hh
  exact he.not_ge (hh.trans (Finset.sum_le_sum fun s _ => boundary_integral p s))

def IsSequence (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧
    ∀ s, Tendsto (fun n => ((boundary s (F n)).card : ℝ)/(F n).card) atTop (𝓝 0)

variable [TopologicalSpace G] [DiscreteTopology G]

theorem finite (m : LeftMean G) (K : Finset G) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset G, F.Nonempty ∧ ∀ s ∈ K, ((boundary s F).card : ℝ) / F.card < ε := by
  have hd : 0 < (K.card : ℝ)+1 := by positivity
  obtain ⟨p,hp⟩ := Reiter.finite m K (div_pos he hd)
  apply finite_of_weight K p
  apply lt_of_le_of_lt (Finset.sum_le_sum fun s hs => (hp s hs).le)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,div_lt_iff₀ hd]
  linarith

theorem exists_sequence [Countable G] (m : LeftMean G) :
    ∃ F : ℕ → Finset G, IsSequence F := by
  obtain ⟨K,hK⟩ := exhaustion G
  choose F hF hf using fun n => finite m (K n) (show 0 < 1/((n:ℝ)+1) by positivity)
  refine ⟨F,hF,fun s => ?_⟩
  apply squeeze_zero' _ _ tendsto_one_div_add_atTop_nhds_zero_nat
  · exact Eventually.of_forall fun n => by positivity
  filter_upwards [hK s] with n hn
  exact (hf n s hn).le

end Szemeredi.Amenable.Folner
