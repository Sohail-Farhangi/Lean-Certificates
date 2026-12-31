module

public import PMix.Exchange

/-!
# Ordered half-open partitions

The same cut calculation works in top and bottom order. Appending the final
letter of an initial segment appends exactly one half-open interval, so both
partitions are exact, including every left endpoint. Translation then identifies
the restricted measures branch by branch.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace PMix

variable {k : ℕ} {x : Fin k → ℝ} (π : Equiv.Perm (Fin k))

theorem cut_nonneg (hx : Normalized x) (i : Fin k) : 0 ≤ cut π x i :=
  Finset.sum_nonneg fun j _ => (hx.1 j).le

theorem cut_sep (hx : Normalized x) {i j : Fin k} (hij : π i < π j) :
    cut π x i + x i ≤ cut π x j := by
  let s := Finset.univ.filter (fun m => π m < π i)
  have hi : i ∉ s := by simp [s]
  have hs : insert i s ⊆ Finset.univ.filter (fun m => π m < π j) := by
    intro m hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hm with rfl | h
    · exact hij
    exact lt_trans (Finset.mem_filter.mp h).2 hij
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := x) hs fun m _ _ => (hx.1 m).le
  rw [Finset.sum_insert hi, add_comm] at h
  exact h

theorem dst_disjoint (hx : Normalized x) :
    Pairwise (fun i j => Disjoint (dst π x i) (dst π x j)) := by
  intro i j hij
  apply Set.Ico_disjoint_Ico.mpr
  rcases lt_or_gt_of_ne (π.injective.ne hij) with h | h
  · exact le_trans (min_le_left _ _) ((cut_sep π hx h).trans (le_max_right _ _))
  · exact le_trans (min_le_right _ _) ((cut_sep π hx h).trans (le_max_left _ _))

theorem src_disjoint (hx : Normalized x) :
    Pairwise (fun i j => Disjoint (src x i) (src x j)) :=
  dst_disjoint 1 hx

private theorem cut_segments (hx : Normalized x) (t : ℝ) (s : Finset (Fin k))
    (hs : ∀ i ∈ s, ∀ j, π j < π i → j ∈ s) :
    (∃ i ∈ s, t ∈ dst π x i) ↔ t ∈ Ico 0 (∑ i ∈ s, x i) := by
  induction s using Finset.induction_on_max_value π with
  | empty => simp
  | insert a s ha hmax ih =>
    have hmem (j) : j ∈ s ↔ π j < π a := by
      constructor
      · intro hj
        exact lt_of_le_of_ne (hmax j hj) fun he => ha (π.injective he ▸ hj)
      · intro hj
        rcases Finset.mem_insert.mp (hs a (Finset.mem_insert_self _ _) j hj) with h | h
        · exact (ne_of_lt hj (congrArg π h)).elim
        exact h
    have hs' : ∀ i ∈ s, ∀ j, π j < π i → j ∈ s :=
      fun i hi j hj => (hmem j).mpr (hj.trans ((hmem i).mp hi))
    have hp : cut π x a = ∑ i ∈ s, x i := by
      unfold cut
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp [hmem]
    rw [Finset.exists_mem_insert, ih hs', Finset.sum_insert ha, add_comm (x a), ← hp,
      or_comm, ← Set.mem_union]
    exact Set.ext_iff.mp (Set.Ico_union_Ico_eq_Ico (cut_nonneg π hx a)
      (le_add_of_nonneg_right (hx.1 a).le)) t

theorem dst_cover (hx : Normalized x) : (⋃ i, dst π x i) = Ico 0 1 := by
  ext t
  simpa only [mem_iUnion, Finset.mem_univ, true_and, hx.2] using
    cut_segments π hx t Finset.univ (fun _ _ j _ => Finset.mem_univ j)

theorem src_cover (hx : Normalized x) : (⋃ i, src x i) = Ico 0 1 :=
  dst_cover 1 hx

theorem src_subset (hx : Normalized x) (i : Fin k) : src x i ⊆ Ico 0 1 :=
  (Set.subset_iUnion (src x) i).trans (src_cover hx).subset

theorem dst_subset (hx : Normalized x) (i : Fin k) : dst π x i ⊆ Ico 0 1 :=
  (Set.subset_iUnion (dst π x) i).trans (dst_cover π hx).subset

theorem dst_preimage (x : Fin k → ℝ) (i : Fin k) :
    (fun t => t + offset π x i) ⁻¹' dst π x i = src x i := by
  unfold src dst offset
  rw [Set.preimage_add_const_Ico, ← sub_add_eq_add_sub, sub_sub_cancel]

theorem exchange_apply (hx : Normalized x) {t : ℝ} {i : Fin k} (ht : t ∈ src x i) :
    exchange π x t = t + offset π x i := by
  unfold exchange
  rw [Finset.sum_eq_single i, indicator_of_mem ht]
  · exact fun j _ hji => indicator_of_notMem
      (fun hj => disjoint_left.mp (src_disjoint hx hji) hj ht) _
  · simp

theorem measurable_exchange (x : Fin k → ℝ) : Measurable (exchange π x) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact (measurable_id.add_const _).indicator measurableSet_Ico

theorem exchange_preserves (hx : Normalized x) :
    MeasurePreserving (exchange π x) μ μ := by
  have h (i : Fin k) :
      (volume.restrict (src x i)).map (exchange π x) = volume.restrict (dst π x i) := by
    have he : exchange π x =ᵐ[volume.restrict (src x i)] fun t => t + offset π x i :=
      (ae_restrict_mem (show MeasurableSet (src x i) from measurableSet_Ico)).mono
        fun _ hi => exchange_apply π hx hi
    rw [Measure.map_congr he, ← dst_preimage π x i]
    exact ((measurePreserving_add_right _ _).restrict_preimage measurableSet_Ico).map_eq
  have hm := measurable_exchange π x
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  have hs := Measure.restrict_iUnion_apply (μ := volume) (s := src x) (src_disjoint hx)
    (fun _ => measurableSet_Ico) (hA.preimage hm)
  have ht := Measure.restrict_iUnion_apply (μ := volume) (s := dst π x) (dst_disjoint π hx)
    (fun _ => measurableSet_Ico) hA
  rw [src_cover hx] at hs
  rw [dst_cover π hx] at ht
  unfold μ
  rw [hs, ht]
  apply tsum_congr
  intro i
  rw [← Measure.map_apply hm hA, h]

theorem exchange_mapsTo_dst (hx : Normalized x) (i : Fin k) :
    MapsTo (exchange π x) (src x i) (dst π x i) := by
  intro t ht
  rw [exchange_apply π hx ht]
  exact (show t ∈ (fun u => u + offset π x i) ⁻¹' dst π x i by
    rw [dst_preimage]
    exact ht)

theorem exchange_bijOn (hx : Normalized x) :
    BijOn (exchange π x) (Ico 0 1) (Ico 0 1) := by
  have pick {t} (ht : t ∈ Ico 0 1) : ∃ i, t ∈ src x i := by
    rw [← src_cover hx] at ht
    exact mem_iUnion.mp ht
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, hi⟩ := pick ht
    exact dst_subset π hx i (exchange_mapsTo_dst π hx i hi)
  · intro a ha b hb he
    obtain ⟨i, hi⟩ := pick ha
    obtain ⟨j, hj⟩ := pick hb
    have hij : i = j := by
      by_contra h
      have ht := exchange_mapsTo_dst π hx i hi
      rw [he] at ht
      exact disjoint_left.mp (dst_disjoint π hx h) ht (exchange_mapsTo_dst π hx j hj)
    subst j
    rw [exchange_apply π hx hi, exchange_apply π hx hj] at he
    exact add_right_cancel he
  · intro t ht
    rw [← dst_cover π hx] at ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    have hs : t - offset π x i ∈ src x i := by
      rw [← dst_preimage π x i, mem_preimage, sub_add_cancel]
      exact hi
    refine ⟨_, src_subset hx i hs, ?_⟩
    rw [exchange_apply π hx hs, sub_add_cancel]

theorem cut_lt_one (hx : Normalized x) (i : Fin k) : cut π x i < 1 :=
  (dst_subset π hx i (show cut π x i ∈ dst π x i from
    ⟨le_rfl, lt_add_of_pos_right _ (hx.1 i)⟩)).2

theorem cut_next (x : Fin k → ℝ) {i j : Fin k} (hij : (π i).val + 1 = (π j).val) :
    cut π x i + x i = cut π x j := by
  have h : (Finset.univ.filter fun m => π m < π j) =
      insert i (Finset.univ.filter fun m => π m < π i) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [Fin.lt_def, ← hij, Nat.lt_succ_iff, ← Fin.le_def, le_iff_eq_or_lt,
      π.injective.eq_iff]
  unfold cut
  rw [h, Finset.sum_insert (by simp), add_comm]

theorem cut_strict (hx : Normalized x) {i j : Fin k} (hij : π i < π j) :
    cut π x i < cut π x j :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (hx.1 i)) (cut_sep π hx hij)

theorem cut_injective (hx : Normalized x) : Function.Injective (cut π x) := by
  intro i j hc
  apply π.injective
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact (cut_strict π hx h).ne hc
  exact (cut_strict π hx h).ne hc.symm

theorem cut_next_iff (hx : Normalized x) {i j : Fin k} :
    cut π x i + x i = cut π x j ↔ (π i).val + 1 = (π j).val := by
  refine ⟨fun he => ?_, cut_next π x⟩
  have hc := lt_of_lt_of_eq (lt_add_of_pos_right _ (hx.1 i)) he
  have hr : π i < π j := by
    rcases lt_trichotomy (π i) (π j) with h | h | h
    · exact h
    · exact (hc.ne (congrArg (cut π x) (π.injective h))).elim
    · exact (not_lt_of_ge (cut_strict π hx h).le hc).elim
  let m : Fin k := ⟨(π i).val + 1, lt_of_le_of_lt hr (π j).isLt⟩
  have hm : (π i).val + 1 = (π (π.symm m)).val := by rw [π.apply_symm_apply]
  have ha := cut_injective π hx ((cut_next π x hm).symm.trans he)
  exact ha ▸ hm

open Filter
open scoped Topology

/-- The positive cuts for a normalized exchange are exactly the noninitial ones. -/
theorem src_cut_pos_iff (hx : Normalized x) {j : Fin k} :
    0 < cut 1 x j ↔ ∃ i : Fin k, i.val + 1 = j.val := by
  constructor
  · intro h
    have hm : j.val ≠ 0 := by
      intro h0
      have hs : (Finset.univ.filter fun m : Fin k => m < j) = ∅ := by
        ext m
        simp [Fin.lt_def, h0]
      change 0 < ∑ m with m < j, x m at h
      simp [hs] at h
    exact ⟨⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)⟩
  · rintro ⟨i, hi⟩
    rw [← cut_next 1 x (i := i) (j := j) hi]
    exact add_pos_of_nonneg_of_pos (cut_nonneg 1 hx i) (hx.1 i)

theorem continuousAt_cut_iff_offset (hx : Normalized x) {i j : Fin k}
    (hij : i.val + 1 = j.val) :
    ContinuousAt (exchange π x) (cut 1 x j) ↔ offset π x i = offset π x j := by
  have he := cut_next 1 x (i := i) (j := j) hij
  have hsep : cut 1 x i < cut 1 x j :=
    lt_of_lt_of_eq (lt_add_of_pos_right _ (hx.1 i)) he
  have hright : cut 1 x j < cut 1 x j + x j := lt_add_of_pos_right _ (hx.1 j)
  have hct : ContinuousAt (fun t : ℝ => t + offset π x i) (cut 1 x j) :=
    continuousAt_id.add continuousAt_const
  constructor
  · intro h
    have hl : ∀ᶠ t in 𝓝[<] cut 1 x j, t ∈ src x i := by
      unfold src
      rw [he]
      exact Ico_mem_nhdsLT hsep
    have heq := tendsto_nhds_unique_of_eventuallyEq
      (hct.continuousWithinAt (s := Iio (cut 1 x j))) h.continuousWithinAt
      (hl.mono fun _ ht => (exchange_apply π hx ht).symm)
    rw [exchange_apply π hx (i := j) (t := cut 1 x j) ⟨le_rfl, hright⟩] at heq
    exact add_left_cancel heq
  · intro h
    apply hct.congr
    filter_upwards [Ioo_mem_nhds hsep hright] with t ht
    rcases lt_or_ge t (cut 1 x j) with hlt | hge
    · exact (exchange_apply π hx (i := i) (t := t)
        ⟨ht.1.le, lt_of_lt_of_eq hlt he.symm⟩).symm
    rw [h]
    exact (exchange_apply π hx (i := j) (t := t) ⟨hge, ht.2⟩).symm

theorem continuousAt_cut_iff (hx : Normalized x) {i j : Fin k}
    (hij : i.val + 1 = j.val) :
    ContinuousAt (exchange π x) (cut 1 x j) ↔ (π i).val + 1 = (π j).val := by
  have he := cut_next 1 x (i := i) (j := j) hij
  rw [continuousAt_cut_iff_offset π hx hij, ← cut_next_iff π hx]
  unfold offset
  rw [sub_eq_sub_iff_add_eq_add, ← he, add_comm (cut 1 x i) (x i), ← add_assoc,
    add_left_inj]

/-- A cut is removable exactly when adjacent top labels occupy consecutive
bottom ranks in the same order. -/
theorem genuine_iff (hx : Normalized x) :
    Genuine π x ↔ ∀ i j : Fin k, i.val + 1 = j.val → (π i).val + 1 ≠ (π j).val := by
  constructor
  · intro h i j hij he
    exact h j ((src_cut_pos_iff hx).mpr ⟨i, hij⟩) ((continuousAt_cut_iff π hx hij).mpr he)
  · intro h j hj hc
    obtain ⟨i, hij⟩ := (src_cut_pos_iff hx).mp hj
    exact h i j hij ((continuousAt_cut_iff π hx hij).mp hc)

end PMix
