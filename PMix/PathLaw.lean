module

public import PMix.Capacity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Path probabilities from infinite flows

Split the unit interval into half-open child intervals at every vertex.
Even a zero-length cylinder has exactly the expected probability. No
boundary choices, product probability, or extension theorem are needed.
-/

public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PMix.Tree

variable {A : Type*}

/-- The first `n` symbols of a one-sided path, in reading order. -/
@[expose] def word (ω : ℕ → A) : ℕ → List A
  | 0 => []
  | n + 1 => word ω n ++ [ω n]

@[simp] theorem length_word (ω : ℕ → A) (n : ℕ) : (word ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [word, ih]

/-- Paths beginning with the prescribed finite word. -/
@[expose] def cyl (w : List A) : Set (ℕ → A) := {ω | word ω w.length = w}

@[simp] theorem cyl_nil : cyl ([] : List A) = univ := by
  ext ω
  simp [cyl, word]

theorem mem_cyl_append {ω : ℕ → A} {w : List A} {a : A} :
    ω ∈ cyl (w ++ [a]) ↔ ω ∈ cyl w ∧ ω w.length = a := by
  simp only [cyl, mem_ofPred_eq, List.length_append, List.length_cons, List.length_nil, word]
  constructor
  · intro h
    have he := List.append_inj h (length_word ω w.length)
    exact ⟨he.1, List.cons.inj he.2 |>.1⟩
  · rintro ⟨hw,ha⟩
    rw [hw, ha]

theorem measurableSet_cyl [MeasurableSpace A] [MeasurableSingletonClass A]
    (w : List A) : MeasurableSet (cyl w) := by
  induction w using List.reverseRecOn with
  | nil => rw [cyl_nil]; exact MeasurableSet.univ
  | append_singleton w a ih =>
    have he : cyl (w ++ [a]) = cyl w ∩ (fun ω => ω w.length) ⁻¹' {a} := by
      ext ω
      exact mem_cyl_append
    rw [he]
    exact ih.inter ((measurableSet_singleton a).preimage (measurable_pi_apply _))

theorem isOpen_cyl [TopologicalSpace A] [DiscreteTopology A] (w : List A) :
    IsOpen (cyl w) := by
  induction w using List.reverseRecOn with
  | nil => rw [cyl_nil]; exact isOpen_univ
  | append_singleton w a ih =>
    have he : cyl (w ++ [a]) = cyl w ∩ (fun ω => ω w.length) ⁻¹' {a} := by
      ext ω
      exact mem_cyl_append
    rw [he]
    exact ih.inter ((isOpen_discrete _).preimage (continuous_apply _))

/-- The path space obtained by forbidding all prefixes of nonpositive
capacity is compact, even when the list of forbidden prefixes is infinite. -/
theorem isCompact_positive [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    (cap : List A → ℝ) : IsCompact {ω : ℕ → A | ∀ n : ℕ, 0 < cap (word ω n)} := by
  have he : {ω : ℕ → A | ∀ n : ℕ, 0 < cap (word ω n)} =
      (⋃ w : List A, ⋃ _ : ¬ 0 < cap w, cyl w)ᶜ := by
    ext ω
    constructor
    · intro h hw
      obtain ⟨w,hw⟩ := mem_iUnion.mp hw
      obtain ⟨hn,hmem⟩ := mem_iUnion.mp hw
      have hpos := h w.length
      rw [show word ω w.length = w from hmem] at hpos
      exact hn hpos
    · intro h n
      by_contra hn
      apply h
      refine mem_iUnion.mpr ⟨word ω n, mem_iUnion.mpr ⟨hn, ?_⟩⟩
      change word ω (word ω n).length = word ω n
      rw [length_word]
  rw [he]
  exact (isOpen_iUnion fun w => isOpen_iUnion fun _ => isOpen_cyl w).isClosed_compl.isCompact

namespace UnitFlow

variable [Fintype A] {cap : List A → ℝ} (ν : UnitFlow cap)

/-- This enumeration gives an auxiliary order, unrelated to any dynamics. -/
private def rank (a : A) := Fintype.equivFin A a

private theorem rank_inj : Function.Injective (rank (A := A)) :=
  (Fintype.equivFin A).injective

private def offset (w : List A) (a : A) : ℝ :=
  ∑ b with rank b < rank a, ν.mass (w ++ [b])

private def start : List A → ℝ :=
  List.reverseRec (motive := fun _ => ℝ) 0 (fun w a u => u + ν.offset w a)

private def cell (w : List A) : Set ℝ :=
  Ico (ν.start w) (ν.start w + ν.mass w)

private theorem cell_nil : ν.cell [] = Ico 0 1 := by
  simp [cell, start, ν.root]

private theorem cell_append (w : List A) (a : A) :
    ν.cell (w ++ [a]) =
    Ico (ν.start w + ν.offset w a) (ν.start w + ν.offset w a + ν.mass (w ++ [a])) := by
  simp [cell, start]

private theorem cell_segments (w : List A) (s : Finset A)
    (hs : ∀ i ∈ s, ∀ j, rank j < rank i → j ∈ s) (t : ℝ) :
    (∃ a ∈ s, t ∈ ν.cell (w ++ [a])) ↔
      t ∈ Ico (ν.start w) (ν.start w + ∑ i ∈ s, ν.mass (w ++ [i])) := by
  classical
  induction s using Finset.induction_on_max_value (rank (A := A)) with
  | empty => simp
  | insert a s ha hmax ih =>
    have hmem (j) : j ∈ s ↔ rank j < rank a := by
      constructor
      · intro hj
        exact lt_of_le_of_ne (hmax j hj) fun he => ha (rank_inj he ▸ hj)
      · intro hj
        rcases Finset.mem_insert.mp (hs a (Finset.mem_insert_self _ _) j hj) with h | h
        · exact (ne_of_lt hj (congrArg rank h)).elim
        exact h
    have hs' : ∀ i ∈ s, ∀ j, rank j < rank i → j ∈ s :=
      fun i hi j hj => (hmem j).mpr (hj.trans ((hmem i).mp hi))
    have hp : ν.offset w a = ∑ i ∈ s, ν.mass (w ++ [i]) := by
      unfold offset
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp [hmem]
    have hnon : 0 ≤ ν.offset w a := Finset.sum_nonneg fun i _ => ν.nonneg _
    rw [Finset.exists_mem_insert, ih hs', Finset.sum_insert ha, add_comm (ν.mass (w ++ [a])),
      ← hp, ← add_assoc, cell_append, or_comm, ← Set.mem_union]
    exact Set.ext_iff.mp (Ico_union_Ico_eq_Ico (le_add_of_nonneg_right hnon)
      (le_add_of_nonneg_right (ν.nonneg _))) t

private theorem cell_split (w : List A) (t : ℝ) :
    (∃ a, t ∈ ν.cell (w ++ [a])) ↔ t ∈ ν.cell w := by
  have h := ν.cell_segments w Finset.univ (fun _ _ j _ => Finset.mem_univ j) t
  simp only [Finset.mem_univ, true_and, ← ν.split w] at h
  exact h

private theorem cell_subset (w : List A) : ν.cell w ⊆ Ico 0 1 := by
  induction w using List.reverseRecOn with
  | nil => exact ν.cell_nil.subset
  | append_singleton w a ih =>
    exact fun t ht => ih ((ν.cell_split w t).mp ⟨a, ht⟩)

private theorem cell_excludes (w : List A) {a b : A} (hab : rank a < rank b) {t : ℝ}
    (ha : t ∈ ν.cell (w ++ [a])) (hb : t ∈ ν.cell (w ++ [b])) : False := by
  classical
  let s := Finset.univ.filter (fun j => rank j < rank a)
  have hn : a ∉ s := by simp [s]
  have hs : insert a s ⊆ Finset.univ.filter (fun j => rank j < rank b) := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact hab
    exact lt_trans (Finset.mem_filter.mp h).2 hab
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun j => ν.mass (w ++ [j])) hs fun j _ _ => ν.nonneg _
  rw [Finset.sum_insert hn, add_comm] at h
  change ν.offset w a + ν.mass (w ++ [a]) ≤ ν.offset w b at h
  rw [cell_append] at ha hb
  apply (not_lt_of_ge hb.1)
  exact ha.2.trans_le ((add_assoc _ _ _).le.trans (add_le_add le_rfl h))

private theorem cell_unique (w : List A) {a b : A} {t : ℝ}
    (ha : t ∈ ν.cell (w ++ [a])) (hb : t ∈ ν.cell (w ++ [b])) : a = b := by
  apply rank_inj
  rcases lt_trichotomy (rank a) (rank b) with h | h | h
  · exact (ν.cell_excludes w h ha hb).elim
  · exact h
  · exact (ν.cell_excludes w h hb ha).elim

private theorem choose_child (w : List A) (t : ℝ) :
    ∃ a, t ∈ ν.cell w → t ∈ ν.cell (w ++ [a]) := by
  by_cases ht : t ∈ ν.cell w
  · obtain ⟨a,ha⟩ := (ν.cell_split w t).mpr ht
    exact ⟨a, fun _ => ha⟩
  · have hz : (0 : ℝ) ∈ ν.cell [] := by rw [cell_nil]; exact ⟨le_rfl,zero_lt_one⟩
    obtain ⟨a,_⟩ := (ν.cell_split [] 0).mpr hz
    exact ⟨a, fun h => (ht h).elim⟩

private def child (w : List A) (t : ℝ) : A := (ν.choose_child w t).choose

private theorem child_mem {w : List A} {t : ℝ} (ht : t ∈ ν.cell w) :
    t ∈ ν.cell (w ++ [ν.child w t]) := (ν.choose_child w t).choose_spec ht

private def walk (t : ℝ) : ℕ → List A
  | 0 => []
  | n + 1 => walk t n ++ [ν.child (walk t n) t]

private def clamp : ℝ → ℝ := (Ico (0 : ℝ) 1).indicator id

private theorem clamp_mem (t : ℝ) : clamp t ∈ Ico (0 : ℝ) 1 := by
  by_cases ht : t ∈ Ico (0 : ℝ) 1
  · rw [clamp, indicator_of_mem ht]
    exact ht
  · rw [clamp, indicator_of_notMem ht]
    exact ⟨le_rfl, zero_lt_one⟩

/-- Decode a path from a point in the original interval. -/
def path (t : ℝ) (n : ℕ) : A := ν.child (ν.walk (clamp t) n) (clamp t)

private theorem word_path (t : ℝ) (n : ℕ) :
    word (ν.path t) n = ν.walk (clamp t) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word, ih, walk]; rfl

private theorem path_cell (w : List A) (t : ℝ) :
    ν.path t ∈ cyl w ↔ clamp t ∈ ν.cell w := by
  induction w using List.reverseRecOn with
  | nil => rw [cyl_nil, cell_nil]; exact iff_of_true (mem_univ _) (clamp_mem _)
  | append_singleton w a ih =>
    rw [mem_cyl_append]
    have hstep (hw : ν.path t ∈ cyl w) : clamp t ∈ ν.cell (w ++ [ν.path t w.length]) := by
      have ht := ih.mp hw
      change word (ν.path t) w.length = w at hw
      rw [path, ← word_path, hw]
      exact ν.child_mem ht
    constructor
    · rintro ⟨hw,rfl⟩
      exact hstep hw
    · intro h
      have hw := ih.mpr ((ν.cell_split w _).mp ⟨a,h⟩)
      exact ⟨hw, ν.cell_unique w (hstep hw) h⟩

variable [MeasurableSpace A]

theorem measurable_path : Measurable ν.path := by
  apply Measurable.of_eval
  intro n
  apply measurable_to_countable'
  intro a
  have he : (fun t => ν.path t n) ⁻¹' {a} =
      ⋃ w : List A, ⋃ _ : w.length = n, clamp ⁻¹' ν.cell (w ++ [a]) := by
    ext t
    constructor
    · intro h
      let w := word (ν.path t) n
      have hw : w.length = n := length_word _ _
      refine mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, ?_⟩⟩
      apply (ν.path_cell _ _).mp
      rw [mem_cyl_append]
      change word (ν.path t) w.length = w ∧ ν.path t w.length = a
      rw [hw]
      exact ⟨rfl,h⟩
    · intro h
      obtain ⟨w,h⟩ := mem_iUnion.mp h
      obtain ⟨hw,h⟩ := mem_iUnion.mp h
      have ha := (mem_cyl_append.mp ((ν.path_cell _ _).mpr h)).2
      rw [hw] at ha
      exact ha
  rw [he]
  refine MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ => ?_
  have hm : Measurable clamp := measurable_id.indicator measurableSet_Ico
  exact measurableSet_Ico.preimage hm

/-- The law on the path space with its usual product sigma algebra. -/
def law : Measure (ℕ → A) := (volume.restrict (Ico (0 : ℝ) 1)).map ν.path

variable [MeasurableSingletonClass A]

theorem law_cyl (w : List A) : ν.law (cyl w) = ENNReal.ofReal (ν.mass w) := by
  rw [law, Measure.map_apply ν.measurable_path (measurableSet_cyl w),
    Measure.restrict_apply ((measurableSet_cyl w).preimage ν.measurable_path)]
  have he : ν.path ⁻¹' cyl w ∩ Ico 0 1 = ν.cell w := by
    ext t
    constructor
    · rintro ⟨ht,h⟩
      have hv := (ν.path_cell _ _).mp ht
      rw [clamp, indicator_of_mem h] at hv
      exact hv
    · intro ht
      have hv := ν.cell_subset w ht
      refine ⟨(ν.path_cell _ _).mpr ?_,hv⟩
      rw [clamp, indicator_of_mem hv]
      exact ht
  rw [he, cell, Real.volume_Ico, add_sub_cancel_left]

instance isProbabilityLaw : IsProbabilityMeasure ν.law where
  measure_univ := by rw [← cyl_nil, law_cyl, ν.root, ENNReal.ofReal_one]

theorem law_cyl_le (w : List A) : ν.law (cyl w) ≤ ENNReal.ofReal (cap w) := by
  rw [law_cyl]
  exact ENNReal.ofReal_le_ofReal (ν.bound w)

/-- With probability one every visited cylinder has strictly positive
capacity. In particular cylinders of forbidden words can safely be discarded. -/
theorem ae_positive : ∀ᵐ ω ∂ν.law, ∀ n : ℕ, 0 < cap (word ω n) := by
  have hw : ∀ᵐ ω ∂ν.law, ∀ w : List A, ω ∈ cyl w → 0 < cap w := by
    apply ae_all_iff.mpr
    intro w
    by_cases h : 0 < cap w
    · exact Filter.Eventually.of_forall fun _ _ => h
    have hz : ν.law (cyl w) = 0 :=
      nonpos_iff_eq_zero.mp ((ν.law_cyl_le w).trans_eq (ENNReal.ofReal_of_nonpos (le_of_not_gt h)))
    filter_upwards [ae_iff.mpr (show ν.law {ω | ¬ω ∉ cyl w} = 0 by simpa using hz)] with ω hω
    exact fun hw => (hω hw).elim
  filter_upwards [hw] with ω h n
  apply h
  change word ω (word ω n).length = word ω n
  rw [length_word]

end UnitFlow
end PMix.Tree
