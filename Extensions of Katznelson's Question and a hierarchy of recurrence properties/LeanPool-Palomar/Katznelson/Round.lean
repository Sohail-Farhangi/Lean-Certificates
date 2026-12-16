module
public import Katznelson.VecLift

/-! Controlling all real linear combinations of uniformly small
representatives modulo a closed (in fact arbitrary) subgroup. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset
variable {d : ℕ} {δ : ℝ} {S : AddSubgroup (Target d)}

def CloseTo (S : AddSubgroup (Target d)) (δ : ℝ) (x : Target d) :=
  ∃ y ∈ S, ‖x-y‖ ≤ δ

theorem round_one (v : RealSpace d) (hv : ‖v‖ ≤ δ)
    (h : ∀ n : ℤ, CloseTo S δ (n • modOne d v)) (r : ℝ) :
    CloseTo S (2 * δ) (modOne d (r • v)) := by
  obtain ⟨w,hw,h₁⟩ := h ⌊r⌋
  refine ⟨w,hw,?_⟩
  have hb : ‖modOne d ((r - (⌊r⌋:ℝ)) • v)‖ ≤ δ := by
    apply (modOne_le _).trans
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (mul_le_of_le_one_left (norm_nonneg v) (by linarith [Int.lt_floor_add_one r])).trans hv
  rw [sub_smul,Int.cast_smul_eq_zsmul,map_sub,map_zsmul] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ (⌊r⌋ • modOne d v) _).trans (by linarith)

theorem round_span {V : Set (RealSpace d)} (hδ : 0 < δ)
    (h : ∀ v ∈ V, ‖v‖ ≤ δ ∧ ∀ n : ℤ, CloseTo S δ (n • modOne d v))
    (v : RealSpace d) (hv : v ∈ Submodule.span ℝ V) :
    CloseTo S (d * (2 * δ)) (modOne d v) := by
  classical
  obtain ⟨b,hb,hs,hi⟩ := exists_linearIndependent ℝ V
  let := hi.finite
  let := Fintype.ofFinite b
  have hk : Fintype.card b ≤ d := by
    simpa [RealSpace,Module.finrank_pi] using hi.fintype_card_le_finrank
  rw [← hs] at hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_iff_of_fintype.mp hv
  have hc (a : b) := round_one a.val (h _ (hb a.property)).1
    (h _ (hb a.property)).2 (c a)
  unfold CloseTo at hc
  choose w hw he using hc
  refine ⟨∑ a, w a,S.sum_mem fun i _ => hw i,?_⟩
  rw [map_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun a _ => he a)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)

theorem CloseTo.shift {x t : Target d} (h : CloseTo S δ (x-t)) (ht : t ∈ S) :
    CloseTo S δ x := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨t+w,S.add_mem ht hw,by rw [← sub_sub]; exact he⟩

theorem round_sum {ι : Type} [Fintype ι] (hδ : 0 < δ)
    (u : ι → Target d) (hu : ∀ i, ∀ n : ℤ, CloseTo S δ (n • u i)) :
    CloseTo S (d * (2 * δ)) (∑ i, u i) := by
  have h (i : ι) : CloseTo S δ (u i) := by simpa using hu i 1
  unfold CloseTo at h
  choose w hw he using h
  choose v hv hn using fun i => lift_vec (u i - w i)
  have hc : ∀ a ∈ Set.range v, ‖a‖ ≤ δ ∧ ∀ n : ℤ, CloseTo S δ (n • modOne d a) := by
    rintro _ ⟨i,rfl⟩
    refine ⟨(hn i).trans (he i),fun n => ?_⟩
    obtain ⟨y,hy,ht⟩ := hu i n
    refine ⟨y - n • w i,S.sub_mem hy (S.zsmul_mem (hw i) _),?_⟩
    rw [hv,smul_sub,sub_sub_sub_cancel_right]
    exact ht
  have hr := round_span hδ hc (∑ i, v i)
    (Submodule.sum_mem _ (fun i _ => Submodule.subset_span (Set.mem_range_self _)))
  simp_rw [map_sum,hv,sum_sub_distrib] at hr
  exact hr.shift (S.sum_mem fun i _ => hw i)

end Katznelson.FiniteRotation
end
