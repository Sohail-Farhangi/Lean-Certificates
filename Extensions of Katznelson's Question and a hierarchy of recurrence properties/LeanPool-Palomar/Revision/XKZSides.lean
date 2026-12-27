module
public import Revision.XKZStage

/-! Take the larger side on the retained positions. A forbidden difference
is impossible in either orientation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

variable {ε : ℝ}

theorem Stage.retain (A : Stage ε) (s : Finset ℤ) :
    ∃ F ⊆ s, (1-ε) * s.card ≤ (2:ℝ)*F.card ∧
      ∀ x ∈ F, ∀ y ∈ F, y-x ∉ A.D := by
  obtain ⟨G,f,hg,hg',_,h⟩ := A.works s
  obtain ⟨a,ha⟩ : ∃ a : ZMod 2, G.card ≤ 2*#{i ∈ G | f i = a} := by
    by_contra! hb
    have hu := sum_lt_sum_of_nonempty univ_nonempty (fun b _ => hb b)
    rw [← mul_sum,← card_eq_sum_card_fiberwise (f:=f) (fun _ _ => mem_univ _),
      sum_const,card_univ,ZMod.card,smul_eq_mul] at hu
    exact (lt_irrefl _ hu)
  refine ⟨G.filter (fun i => f i = a),(filter_subset _ _).trans hg,?_,?_⟩
  · have he := mul_le_mul_of_nonneg_right A.lt.le (Nat.cast_nonneg (α:=ℝ) s.card)
    have hs : (G.card:ℝ) ≤ 2 * (#{i ∈ G | f i = a}:ℝ) := by exact_mod_cast ha
    linarith
  · intro x hx y hy hyx
    obtain ⟨gx,hx⟩ := mem_filter.mp hx
    obtain ⟨_,hy⟩ := mem_filter.mp hy
    have ee := h x gx (y-x) hyx
    rw [add_sub_cancel,hy,hx] at ee
    exact (show ∀ a : ZMod 2, a ≠ a+1 by decide) _ ee

end Katznelson.Correspondence.Kriz
end
