module

public import PMix.BranchLaw
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Finite dictionaries containing prescribed branches (§4)

Use countable subadditivity on the almost-everywhere cover and take a
finite partial sum of the volumes. This does not require the branches to
cover the boundary, or even that the ambient measure be finite. A branch
of zero volume can be dropped, and any prescribed list of positive-volume
branches can be included. Relabelling by a finite ordinal keeps the actual
branch maps, hence also the cylinders and all uniform-word estimates.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Classical

namespace PMix.Tree

variable {I J X : Type*}

/-- A purely measure-theoretic selection lemma. The selected sum exceeds
any fixed threshold strictly below the normalized mass of the base. -/
theorem finite_volume_selection [MeasurableSpace X] [Countable I]
    {V : Measure X} {base : Set X} (U : I → Set X)
    (hbase : V.real base = 1) (hsub : ∀ i, U i ⊆ base)
    (hcover : base ≤ᵐ[V] ⋃ i, U i)
    (F : Finset I) (hpos : ∀ i ∈ F, 0 < V.real (U i))
    {z : ℝ} (hz : z < 1) :
    ∃ T : Finset I, F ⊆ T ∧ (∀ i ∈ T, 0 < V.real (U i)) ∧
      z < ∑ i ∈ T, V.real (U i) := by
  have hb : V base = 1 := (ENNReal.toReal_eq_one_iff _).mp hbase
  have hfin (i : I) : V (U i) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hb]; exact ENNReal.one_ne_top) (measure_mono (hsub i))
  have hsum : ENNReal.ofReal z < ∑' i, V (U i) := by
    refine lt_of_lt_of_le ?_ ((measure_mono_ae hcover).trans (measure_iUnion_le U))
    rw [hb, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hz
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hsum
  obtain ⟨T, ht⟩ := hsum
  have hlarge : z < ∑ i ∈ T, V.real (U i) := by
    have ht' := ENNReal.toReal_strict_mono
      (ENNReal.sum_ne_top.mpr fun i _ ↦ hfin i) ht
    rw [ENNReal.toReal_ofReal', ENNReal.toReal_sum (fun i _ ↦ hfin i)] at ht'
    exact (le_max_left _ _).trans_lt ht'
  let G := T ∪ F
  let W := G.filter (fun i ↦ 0 < V.real (U i))
  refine ⟨W, fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hi, hpos i hi⟩,
    fun i hi ↦ (Finset.mem_filter.mp hi).2, ?_⟩
  have he : ∑ i ∈ W, V.real (U i) = ∑ i ∈ G, V.real (U i) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    exact le_antisymm (le_of_not_gt fun hp ↦ hn (Finset.mem_filter.mpr ⟨hi,hp⟩))
      measureReal_nonneg
  rw [he]
  exact hlarge.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    Finset.subset_union_left (fun _ _ _ ↦ measureReal_nonneg))

namespace Branches

variable [MetricSpace X] (S : Branches I X) (e : J ↪ I)

/-- Keep only the branches in the image of the embedding `e`. -/
def relabel : Branches J X where
  base := S.base
  branch j := S.branch (e j)
  nonempty := S.nonempty
  compact := S.compact
  cont j := S.cont (e j)
  into j := S.into (e j)
  inj j := S.inj (e j)
  sep _ _ h := S.sep _ _ (e.injective.ne h)

@[simp] theorem relabel_base : (S.relabel e).base = S.base := rfl

@[simp] theorem relabel_branch (j : J) : (S.relabel e).branch j = S.branch (e j) := rfl

theorem relabel_act (w : List J) : (S.relabel e).act w = S.act (w.map e) := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [List.map_cons, act, act, ih, relabel_branch]

theorem relabel_U (w : List J) : (S.relabel e).U w = S.U (w.map e) := by
  rw [U, relabel_base, relabel_act, U]

@[simp] theorem relabel_singleton (j : J) : (S.relabel e).U [j] = S.U [e j] := rfl

theorem relabel_shrinks {M a : ℝ} (hs : S.Shrinks M a) : (S.relabel e).Shrinks M a := by
  intro w hw
  rw [relabel_U]
  simpa only [List.length_map] using hs (w.map e) (by simpa only [List.length_map] using hw)

theorem relabel_code {M a : ℝ} (hs : S.Shrinks M a) (hM : 0 < M) (ha : 0 < a)
    (ω : ℕ → J) : (S.relabel e).code ω = S.code (e ∘ ω) := by
  apply S.code_unique hs hM ha
  intro n
  have hw : word (e ∘ ω) n = (word ω n).map e := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [word, List.map_append, ih, List.map_cons, List.map_nil,
        Function.comp_apply]
  rw [hw, ← relabel_U]
  exact (S.relabel e).code_mem ω n

theorem act_inj (w : List I) : InjOn (S.act w) S.base := by
  induction w with
  | nil => exact fun _ _ _ _ h ↦ h
  | cons i w ih =>
    exact (S.inj i).comp ih (fun x hx ↦ S.U_subset w (mem_image_of_mem _ hx))

/-- The alphabet of all blocks of a common positive length. -/
def blocks (N : ℕ) (hN : 0 < N) : Branches {w : List I // w.length = N} X where
  base := S.base
  branch w := S.act w.val
  nonempty := S.nonempty
  compact := S.compact
  cont w := S.act_cont w.val
  into w := by
    obtain ⟨w, hw⟩ := w
    cases w with
    | nil => simp at hw; omega
    | cons i w => exact (S.into i).comp (S.act_maps w)
  inj w := S.act_inj w.val
  sep v w h := S.U_disjoint (v.property.trans w.property.symm) (fun he ↦ h (Subtype.ext he))

@[simp] theorem blocks_singleton {N : ℕ} (hN : 0 < N) (w : {w : List I // w.length = N}) :
    (S.blocks N hN).U [w] = S.U w.val := rfl

variable [MeasurableSpace X] (V : Measure X)

/-- A countable cover modulo null sets persists at every depth provided
that each branch maps null subsets of the section to null sets. -/
theorem cover_words [Countable I] (hcover : S.base ≤ᵐ[V] ⋃ i, S.U [i])
    (hnull : ∀ i, ∀ t ⊆ S.base, V t = 0 → V (S.branch i '' t) = 0) (N : ℕ) :
    S.base ≤ᵐ[V] ⋃ w : {w : List I // w.length = N}, S.U w.val := by
  induction N with
  | zero =>
    exact Filter.Eventually.of_forall fun x hx ↦
      mem_iUnion.mpr ⟨⟨[], rfl⟩, by simpa using hx⟩
  | succ n ih =>
    let E := ⋃ w : {w : List I // w.length = n}, S.U w.val
    let bad := {x | ¬ (x ∈ S.base → x ∈ E)}
    have hbad : V bad = 0 := ae_iff.mp ih
    have hsub : bad ⊆ S.base := fun _ hx ↦ by
      by_contra hn
      exact hx (fun h ↦ False.elim (hn h))
    have he : ∀ᵐ x ∂V, ∀ i, x ∉ S.branch i '' bad :=
      ae_all_iff.mpr fun i ↦ measure_eq_zero_iff_ae_notMem.mp (hnull i bad hsub hbad)
    filter_upwards [hcover, he] with x hx hx' hbase
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hx hbase)
    rw [U_cons, U_nil] at hi
    obtain ⟨y, hy, rfl⟩ := hi
    have hgood : y ∈ E := by
      by_contra hn
      exact hx' i ⟨y, fun hb ↦ hn (hb hy), rfl⟩
    obtain ⟨w, hw⟩ := mem_iUnion.mp hgood
    refine mem_iUnion.mpr ⟨⟨i :: w.val, by simp [w.property]⟩, ?_⟩
    change S.branch i y ∈ S.U (i :: w.val)
    rw [U_cons]
    exact mem_image_of_mem (S.branch i) hw

/-- It suffices to check preservation of null sets on measurable sets,
since a null set in the section has a measurable null superset there. -/
theorem null_images_of_measurable (hs : MeasurableSet S.base)
    (hnull : ∀ i, ∀ t ⊆ S.base, MeasurableSet t → V t = 0 → V (S.branch i '' t) = 0) :
    ∀ i, ∀ t ⊆ S.base, V t = 0 → V (S.branch i '' t) = 0 := by
  intro i t ht hzero
  have h : t ⊆ toMeasurable V t ∩ S.base := subset_inter (subset_toMeasurable V t) ht
  have he : V (toMeasurable V t ∩ S.base) = 0 :=
    measure_mono_null inter_subset_left ((measure_toMeasurable t).trans hzero)
  exact measure_mono_null (image_mono h) (hnull i _ inter_subset_right
    ((measurableSet_toMeasurable V t).inter hs) he)

theorem cover_blocks [Countable I] (hcover : S.base ≤ᵐ[V] ⋃ i, S.U [i])
    (hnull : ∀ i, ∀ t ⊆ S.base, V t = 0 → V (S.branch i '' t) = 0)
    {N : ℕ} (hN : 0 < N) :
    (S.blocks N hN).base ≤ᵐ[V] ⋃ w, (S.blocks N hN).U [w] :=
  S.cover_words V hcover hnull N

/-- The selected labels and the quantitative coverage needed for the
normalized finite-volume law. -/
structure Selection (F : Finset I) where
  m : ℕ
  label : Fin m ↪ I
  contains : ∀ i ∈ F, ∃ j, label j = i
  positive : ∀ j, 0 < V.real (S.U [label j])
  coverage : 1 / 2 ≤ (S.relabel label).Z V

theorem exists_selection [Countable I]
    (hbase : V.real S.base = 1) (hcover : S.base ≤ᵐ[V] ⋃ i, S.U [i])
    (F : Finset I) (hpos : ∀ i ∈ F, 0 < V.real (S.U [i])) :
    Nonempty (S.Selection V F) := by
  obtain ⟨T, hF, hT, hbig⟩ := finite_volume_selection (fun i ↦ S.U [i])
    hbase (fun _ ↦ S.U_subset _) hcover F hpos (z := 1 / 2) (by norm_num)
  let b := (Fintype.equivFin T).symm
  let g := b.toEmbedding.trans (Function.Embedding.subtype (fun i ↦ i ∈ T))
  refine ⟨⟨_, g, ?_, fun j ↦ hT _ (b j).property, ?_⟩⟩
  · intro i hi
    obtain ⟨j, hj⟩ := b.surjective ⟨i, hF hi⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  · change 1 / 2 ≤ ∑ j, V.real (S.U [(b j).val])
    rw [Equiv.sum_comp b (fun i : T ↦ V.real (S.U [i.val]))]
    rw [← Finset.sum_attach, Finset.attach_eq_univ] at hbig
    exact hbig.le

/-- Disjointness gives the other side of the normalization bound. -/
theorem Z_le_one [Fintype I] [BorelSpace X] (hbase : V.real S.base = 1)
    (hs : IsSigmaCompact S.base) : S.Z V ≤ 1 := by
  have hb : V S.base ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.toReal_eq_one_iff _).mp hbase).le
  have hdis : Pairwise (fun i j : I ↦ Disjoint (S.U [i]) (S.U [j])) :=
    fun _ _ hij ↦ S.U_disjoint rfl (fun h ↦ hij (List.cons.inj h).1)
  rw [Z, ← measureReal_iUnion_fintype (f := fun i ↦ S.U [i]) hdis
    (fun i ↦ S.U_measurable hs [i])
    (fun i ↦ ne_top_of_le_ne_top hb (measure_mono (S.U_subset [i])))]
  exact (measureReal_mono (iUnion_subset fun i ↦ S.U_subset [i]) hb).trans_eq hbase

/-- Choose a finite dictionary of equal-length words directly from the
original countable family, keeping all the prescribed words. -/
theorem exists_block_selection [Countable I] (hbase : V.real S.base = 1)
    (hcover : S.base ≤ᵐ[V] ⋃ i, S.U [i])
    (hnull : ∀ i, ∀ t ⊆ S.base, V t = 0 → V (S.branch i '' t) = 0)
    {N : ℕ} (hN : 0 < N) (F : Finset {w : List I // w.length = N})
    (hpos : ∀ w ∈ F, 0 < V.real (S.U w.val)) :
    Nonempty ((S.blocks N hN).Selection V F) :=
  (S.blocks N hN).exists_selection V hbase (S.cover_blocks V hcover hnull hN) F hpos

namespace Selection

variable {S V} {F : Finset I} (L : S.Selection V F)

/-- A prescribed period becomes a definite symbol of the new alphabet. -/
def index (p : I) (hp : p ∈ F) : Fin L.m := (L.contains p hp).choose

@[simp] theorem label_index (p : I) (hp : p ∈ F) : L.label (L.index p hp) = p :=
  (L.contains p hp).choose_spec

/-- An exact uniform word presentation of the original alphabet pulls
back along the selected labels; word lengths are unchanged. -/
theorem uniform_words {A : Type*} {T : Branches A X} {N : ℕ} (f : I → List A)
    (hbase : S.base = T.base) (hf : ∀ i, S.branch i = T.act (f i))
    (hlen : ∀ i, (f i).length = N) :
    (S.relabel L.label).base = T.base ∧
    (∀ j, (S.relabel L.label).branch j = T.act ((f ∘ L.label) j)) ∧
    ∀ j, ((f ∘ L.label) j).length = N :=
  ⟨hbase, fun j ↦ hf (L.label j), fun j ↦ hlen (L.label j)⟩

/-- Transfer distortion on all original cylinders and the periodic
volume bound, with the same constants, to a finite dictionary. -/
def branchLaw (p : I) (hp : p ∈ F) (D B : ℝ)
    (hbase : V.real S.base = 1)
    (hdist : ∀ w : List I, ∀ i : I,
      V.real (S.U w) * V.real (S.U [i]) ≤ D * V.real (S.U (w ++ [i])))
    (hD : 1 ≤ D) (hper : Real.exp (-B) ≤ V.real (S.U [p])) (hB : 0 ≤ B) :
    BranchLaw (S.relabel L.label) V where
  period := L.index p hp
  D := D
  B := B
  base := hbase
  pos := L.positive
  coverage := L.coverage
  distortion w i := by
    rw [relabel_U, relabel_singleton, relabel_U, List.map_append]
    exact hdist (w.map L.label) (L.label i)
  one_le := hD
  periodic := by rw [relabel_singleton, label_index]; exact hper
  cost := hB

end Selection

omit [MeasurableSpace X] in
/-- Concatenating the block letters gives the original exact cylinder. -/
theorem blocks_U {N : ℕ} (hN : 0 < N) (w : List {w : List I // w.length = N}) :
    (S.blocks N hN).U w = S.U (w.flatMap Subtype.val) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [U_cons, ih, List.flatMap_cons, U, U, act_append, image_comp]
    rfl

/-- A uniform distortion estimate on arbitrary original words implies
the one-step estimate at the block level, without paying an extra factor. -/
theorem blocks_distortion {D : ℝ}
    (hdist : ∀ w v : List I, V.real (S.U w) * V.real (S.U v) ≤
      D * V.real (S.U (w ++ v))) {N : ℕ} (hN : 0 < N)
    (w : List {w : List I // w.length = N}) (i : {w : List I // w.length = N}) :
    V.real ((S.blocks N hN).U w) * V.real ((S.blocks N hN).U [i]) ≤
      D * V.real ((S.blocks N hN).U (w ++ [i])) := by
  rw [blocks_U, blocks_singleton, blocks_U, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  exact hdist _ _

end Branches
end PMix.Tree
