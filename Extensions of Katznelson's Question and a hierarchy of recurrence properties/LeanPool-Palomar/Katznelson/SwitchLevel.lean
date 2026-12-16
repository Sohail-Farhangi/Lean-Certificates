module
public import Katznelson.SwitchCrest

/-! An alternative to the product cutoff: the first band reaching three halves has weight one, and a predecessor reaching two erases the whole later tail. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {f g : Fin B → ℝ} {b : Fin B} {ε : ℝ}

def level (f : Fin B → ℝ) (b : Fin B) :=
  min (clip (2*f b-2)) (clip (4-2*crest f b))

theorem level_mem (f : Fin B → ℝ) (b : Fin B) : level f b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (clip_mem _).1 (clip_mem _).1,(min_le_left _ _).trans (clip_mem _).2⟩

theorem level_pos (h : 0 < level f b) : 1 < f b := by
  by_contra! he
  have hd := h.trans_le (min_le_left _ _)
  rw [clip_zero (by linarith)] at hd
  exact lt_irrefl _ hd

theorem level_max (h : 3/2 ≤ f b) (hg : ∀ i < b, f i ≤ 3/2) : level f b = 1 := by
  have he := crest_le (by norm_num : (0:ℝ) ≤ 3/2) hg
  rw [level,clip_one (by linarith),clip_one (by linarith),min_self]

theorem blocked {i : Fin B} (hi : i < b) (h : 2 ≤ f i) : level f b = 0 := by
  have he := h.trans (under hi)
  rw [level,clip_zero (z:=4-2*crest f b) (by linarith),min_eq_right (clip_mem _).1]

theorem level_same (h : ∀ i ≤ b, f i = g i) : level f b = level g b := by
  rw [level,level,h b le_rfl,crest_same (f:=f) (g:=g) (fun i hi => h i hi.le)]

theorem reaches (h : ∃ i, 3/2 ≤ f i) : ∃ i, level f i = 1 := by
  classical
  let S := univ.filter fun i => 3/2 ≤ f i
  obtain ⟨i,hi⟩ := h
  have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨S.min' hn,level_max (mem_filter.mp (S.min'_mem hn)).2 ?_⟩
  intro j hj
  exact le_of_not_gt fun hh => hj.not_ge (min'_le S j (mem_filter.mpr ⟨mem_univ _,hh.le⟩))


theorem min_close {x y p q : ℝ} (h : |x-y| ≤ ε) (a : |p-q| ≤ ε) :
    |min x p - min y q| ≤ ε := by
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add',
    ← min_add_add_right,← min_add_add_right]
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add'] at h a
  exact ⟨min_le_min h.1 a.1,min_le_min h.2 a.2⟩

theorem level_close (he : 0 ≤ ε) (h : ∀ i, |f i - g i| ≤ ε) :
    |level f b - level g b| ≤ 2*ε := by
  apply min_close
  · apply clip_close
    rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (h b) (by norm_num)
  apply clip_close
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (crest_close he h) (by norm_num)

end Katznelson.Switches
end
