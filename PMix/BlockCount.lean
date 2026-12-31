module

public import PMix.Consequences

/-! # Lebesgue counting for failures with a fixed separation time -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace PMix.Cuts

theorem count_block {E : Set ℝ} {s : Finset ℕ} {W : ℕ → Set ℝ}
    {c : ℝ} {D : ℕ}
    (hs : ∀ i ∈ s, W i ⊆ E) (hm : ∀ i ∈ s, MeasurableSet (W i))
    (hl : ∀ i ∈ s, c ≤ μ.real (W i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i < j → j < i+D → Disjoint (W i) (W j))
    (b : ℕ) : ((s ∩ Finset.Ico b (b+D)).card:ℝ) * c ≤ μ.real E := by
  let V := s ∩ Finset.Ico b (b+D)
  have hv (i : ℕ) (hi : i ∈ V) := Finset.mem_inter.mp hi
  have he : PairwiseDisjoint (↑V) W := by
    intro i hi j hj hn
    have hi' := Finset.mem_Ico.mp (hv i hi).2
    have hj' := Finset.mem_Ico.mp (hv j hj).2
    rcases hn.lt_or_gt with hh|hh
    · exact hd _ (hv i hi).1 _ (hv j hj).1 hh (by omega)
    exact (hd _ (hv j hj).1 _ (hv i hi).1 hh (by omega)).symm
  have hu : (⋃ i ∈ V, W i) ⊆ E := iUnion₂_subset fun i hi ↦ hs i (hv i hi).1
  have hh := measureReal_mono (μ:=μ) hu (measure_ne_top _ _)
  rw [measureReal_biUnion_finset he (fun i hi ↦ hm i (hv i hi).1)] at hh
  simpa using (Finset.sum_le_sum (s:=V) (fun i hi ↦ hl i (hv i hi).1)).trans hh

theorem count_all {s : Finset ℕ} {c L : ℝ} {D : ℕ} (hc : 0 ≤ c)
    (hh : ∀ b, ((s ∩ Finset.Ico b (b+D)).card:ℝ)*c ≤ L)
    {N : ℕ} (hu : ∀ i ∈ s, i < N*D) : (s.card:ℝ)*c ≤ N*L := by
  have hb (n : ℕ) : ((s ∩ Finset.range (n*D)).card:ℝ)*c ≤ n*L := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
      have hi : s ∩ Finset.range (n*D + D) ⊆
          s ∩ Finset.range (n*D) ∪ s ∩ Finset.Ico (n*D) (n*D+D) := by
        intro i ht
        simp only [Finset.mem_inter,Finset.mem_range,Finset.mem_union,Finset.mem_Ico] at ht ⊢
        rcases lt_or_ge i (n*D) with h|h
        · exact .inl ⟨ht.1,h⟩
        exact .inr ⟨ht.1,h,ht.2⟩
      apply (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_le_card hi).trans (Finset.card_union_le _ _))) hc).trans
      rw [Nat.cast_add,add_mul]
      exact add_le_add ih (hh _)
  have hx : s ⊆ Finset.range (N*D) := fun i hi ↦ Finset.mem_range.mpr (hu i hi)
  simpa only [Finset.inter_eq_left.mpr hx] using hb N

end PMix.Cuts
