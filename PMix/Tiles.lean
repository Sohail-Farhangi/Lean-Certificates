module

public import PMix.Alignment

/-! # Turning lower density on fine cells into lower density on a measurable test -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PMix

/-- A finite partition on which every cell carries at least the indicated
proportion of a set. The index set is allowed to change with the scale. -/
structure Tiles (S : Set ℝ) (c e : ℝ) where
  I : Type
  finite : Fintype I
  cell : I → Set ℝ
  cover : Ico (0:ℝ) 1 ⊆ ⋃ i, cell i
  meas : ∀ i, MeasurableSet (cell i)
  disj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  diam : ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, dist x y ≤ e
  lower : ∀ i, c * μ.real (cell i) ≤ μ.real (cell i ∩ S)

variable {S K U A : Set ℝ} {c e r : ℝ}

theorem Tiles.bound (P : Tiles S c e) (hs : MeasurableSet S) (hc : 0 ≤ c)
    (he : e < r) (hku : Metric.thickening r K ⊆ U) :
    c * μ.real K ≤ μ.real (U ∩ S) := by
  classical
  let _ := P.finite
  let F := Finset.univ.filter (fun i ↦ (P.cell i ∩ K).Nonempty)
  have hk : K ≤ᵐ[μ] ⋃ i ∈ F, P.cell i := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Ico] with x hx
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp (P.cover hx)
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hi,h⟩,hi⟩
  have hu : (⋃ i ∈ F, P.cell i ∩ S) ⊆ U ∩ S := by
    intro x hx
    obtain ⟨i,hi,hx',hxs⟩ := mem_iUnion₂.mp hx
    obtain ⟨y,hy,hy'⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨hku (Metric.mem_thickening_iff.mpr ⟨y,hy',(P.diam i _ hx' _ hy).trans_lt he⟩),hxs⟩
  have hd : Set.PairwiseDisjoint (↑F : Set P.I) (fun i ↦ P.cell i ∩ S) :=
    fun _ _ _ _ h ↦ (P.disj _ _ h).mono inter_subset_left inter_subset_left
  have hk' : μ.real K ≤ μ.real (⋃ i ∈ F, P.cell i) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hk)
  apply (mul_le_mul_of_nonneg_left
    (hk'.trans (measureReal_biUnion_finset_le F P.cell)) hc).trans
  apply le_trans _ (measureReal_mono hu)
  rw [Finset.mul_sum,measureReal_biUnion_finset hd (fun i _ ↦ (P.meas i).inter hs)]
  exact Finset.sum_le_sum fun i _ ↦ P.lower i


theorem tiles_lower {s : ℕ → Set ℝ} {a : ℕ → ℝ}
    (hc : 0 < c) (hm : ∀ n, MeasurableSet (s n))
    (ha : Tendsto a atTop (𝓝 0)) (h : ∀ n, Nonempty (Tiles (s n) c (a n)))
    (hA : MeasurableSet A) :
    c * μ.real A ≤ liminf (fun n ↦ μ.real (A ∩ s n)) atTop := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ μ.real (A ∩ s n)) :=
    isBoundedUnder_of_eventually_le (a := μ.real A)
      (Eventually.of_forall fun _ ↦ measureReal_mono inter_subset_left)
  rw [le_liminf_iff hb.isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (a := (0:ℝ)) (Eventually.of_forall fun _ ↦ measureReal_nonneg))]
  intro b hlt
  let ε := (c * μ.real A - b)/(c+1)
  have he : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have he' := (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨K,hKA,hK,hsmall⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ _) he'
  obtain ⟨U,hAU,hU,_,htiny⟩ := hA.exists_isOpen_sdiff_lt (measure_ne_top μ _) he'
  obtain ⟨r,hr,hrU⟩ := hK.exists_thickening_subset_open hU (hKA.trans hAU)
  have err {D : Set ℝ} (h : μ D < ENNReal.ofReal ε) : μ.real D < ε := by
    have h' := (ENNReal.toReal_lt_toReal (measure_ne_top μ D) ENNReal.ofReal_ne_top).mpr h
    rwa [ENNReal.toReal_ofReal he.le] at h'
  have hs := err hsmall
  rw [measureReal_sdiff hKA hK.measurableSet] at hs
  filter_upwards [ha.eventually (gt_mem_nhds hr)] with n hn
  obtain ⟨P⟩ := h n
  have hu : U ∩ s n ⊆ A ∩ s n ∪ (U \ A) := by grind
  have hl := (P.bound (hm n) hc.le hn hrU).trans ((measureReal_mono hu).trans
    (measureReal_union_le _ _))
  have heq : ε * (c+1) = c * μ.real A - b := div_mul_cancel₀ _ (by positivity)
  linarith only [hl,heq,err htiny,mul_lt_mul_of_pos_left hs hc]

end PMix
