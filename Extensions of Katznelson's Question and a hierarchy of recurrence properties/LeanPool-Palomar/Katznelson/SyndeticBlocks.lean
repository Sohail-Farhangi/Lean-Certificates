module
public import Katznelson.Banach
public import Katznelson.Dynamics

/-! Syndeticity implies a fixed lower bound for the best translate of every interval. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


open Finset

theorem positive_syndetic {A : Set ℤ} (h : Syndetic A) : Positive A := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨j,hj,_⟩ := hF 0
  have hn : F.Nonempty := ⟨j,hj⟩
  have hp := hn.card_pos
  refine ⟨1/(F.card : ℝ),by positivity,fun N => ⟨N,le_rfl,?_⟩⟩
  have sub : range (N+1) ⊆ F.biUnion (fun a => offsets A a N) := by
    intro i hi
    obtain ⟨v,hv,h⟩ := hF i
    exact mem_biUnion.mpr ⟨v,hv,mem_offsets.mpr ⟨mem_range.mp hi,by rw [add_comm]; exact h⟩⟩
  obtain ⟨a,_,ha⟩ := exists_max_image F (fun t => (offsets A t N).card) hn
  have hc : N+1 ≤ F.card * (offsets A a N).card := calc
    _ = (range (N+1)).card := (card_range _).symm
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ t ∈ F, (offsets A t N).card := card_biUnion_le
    _ ≤ ∑ _t ∈ F, (offsets A a N).card := sum_le_sum ha
    _ = _ := by simp
  refine ⟨a,?_⟩
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast hc


theorem keep_pair {A D : Set ℤ} (ha : Positive A) (hd : ¬ Positive D) (t : ℤ) :
    ∃ b ∈ A, b ∉ D ∧ b+t ∉ D := by
  by_contra he
  apply hd
  obtain ⟨δ,hδ,h⟩ := ha
  refine ⟨δ/2,by positivity,fun N => ?_⟩
  obtain ⟨m,hm,a,hu⟩ := h N
  have sub : offsets A a m ⊆ offsets D a m ∪ offsets D (a+t) m := by
    intro i hi
    obtain ⟨hl,hx⟩ := mem_offsets.mp hi
    by_cases hw : a+i ∈ D
    · exact mem_union.mpr (.inl (mem_offsets.mpr ⟨hl,hw⟩))
    have hy : a+i+t ∈ D := by_contra (fun h₀ => he ⟨_,hx,hw,h₀⟩)
    rw [add_right_comm] at hy
    exact mem_union.mpr (.inr (mem_offsets.mpr ⟨hl,hy⟩))
  have hcard := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hv : ((offsets A a m).card : ℝ) ≤
      ((offsets D a m).card : ℝ) + (offsets D (a+t) m).card := by exact_mod_cast hcard
  refine ⟨m,hm,?_⟩
  rcases le_total ((offsets D a m).card : ℝ) ((offsets D (a+t) m).card : ℝ) with hc|hc
  · exact ⟨a+t,by linarith⟩
  exact ⟨a,by linarith⟩

end Katznelson.Paper
end
