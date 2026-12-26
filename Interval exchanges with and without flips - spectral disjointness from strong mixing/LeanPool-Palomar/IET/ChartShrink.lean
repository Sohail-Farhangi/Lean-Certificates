module
public import IET.ChartTie

/-! # The two interval rows of a strict Rauzy step -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical

namespace Step
variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {L : Layout ι} {r : ι → ℝ}
    {a b i j : ι} {left : Bool} {x w : ι → ℝ}

def cut (w : ι → ℝ) (a b : ι) (i : ι) := if i = a then w i - w b else w i
def start (left : Bool) (t : ℝ) := if left then t else 0
def offset (left : Bool) (u t : ℝ) := if left then 0 else u-t

def shrink (x w : ι → ℝ) (left : Bool) (a b i : ι) :=
  if i = a then x i + start left (w b) else x i

def splitAt (x w : ι → ℝ) (left : Bool) (a b i : ι) :=
  if i = b then x a + offset left (w a) (w b) else shrink x w left a b i

def unitBase : Base := ⟨0,1,zero_lt_one,le_rfl,by norm_num⟩

omit [Fintype ι] in
theorem cut_pos (hw : ∀ i, 0 < w i) (ht : w b < w a) (j : ι) :
    0 < cut w a b j := by
  by_cases h : j = a
  · subst j; simp [cut,ht]
  simp [cut,h,hw]

theorem cut_sum (hw : ∑ i, w i = 1) (a b : ι) : ∑ j, cut w a b j = 1 - w b := by
  have he (j : ι) : cut w a b j = w j - (if j = a then w b else 0) := by
    unfold cut
    split <;> simp_all
  simp_rw [he]
  rw [Finset.sum_sub_distrib,hw]
  simp

omit [Fintype ι] in
theorem sub_shrink (hw : ∀ i, 0 < w i) (left : Bool) (x : ι → ℝ) (a b i : ι) :
    Ioo (shrink x w left a b i) (shrink x w left a b i + cut w a b i) ⊆
      Ioo (x i) (x i + w i) := by
  apply Ioo_subset_Ioo <;> unfold shrink <;> try unfold cut
  all_goals
    split <;> cases left <;> simp [start, *]
    linarith [hw b]

omit [Fintype ι] in
theorem shrunken (hw : ∀ i, 0 < w i) (hs : w b < 1) (ht : w b < w a)
    (hr : Row unitBase w x) (he : Ends left (x a) (w a)) :
    Row (trim left (w b) (hw b) hs) (cut w a b) (shrink x w left a b) := by
  constructor
  · intro i
    have hh := hr.inside i
    simp [unitBase] at hh
    by_cases h : i = a
    · subst i
      constructor <;> cases left <;> simp [shrink,start,cut,trim,Ends] at he ⊢ <;>
        linarith [hh.1,hh.2,hw b]
    have hd : Disjoint (Ioo (x i) (x i + w i)) (Ioo (x a) (x a + w a)) := hr.disjoint h
    rw [Ioo_disjoint_Ioo,min_le_iff,le_max_iff,le_max_iff] at hd
    constructor <;> cases left <;> simp [Ends,shrink,cut,h,trim] at he ⊢ <;>
      rcases hd with (h'|h')|(h'|h') <;>
        linarith [hh.1,hh.2,hw i,hw a]
  intro i j h
  exact (hr.disjoint h).mono (sub_shrink hw _ _ _ _ _) (sub_shrink hw _ _ _ _ _)

omit [Fintype ι] in
theorem kept (hw : ∀ i, 0 < w i) (hs : w b < 1) (ht : w b < w a)
    (hr : Row unitBase w x) (he : Ends left (x b) (w b)) {i : ι} (hi : i ≠ b) :
    (trim left (w b) (hw b) hs).u ≤ shrink x w left a b i ∧
      shrink x w left a b i + cut w a b i ≤
        (trim left (w b) (hw b) hs).u + (trim left (w b) (hw b) hs).a := by
  have hh := hr.inside i
  simp [unitBase] at hh
  have h₀ := he.remains (hw b) hs (hw i) hh (hr.disjoint hi)
  have h₁ := (Ioo_subset_Ioo_iff
    (lt_add_of_pos_right (shrink x w left a b i) (cut_pos hw ht i))).mp
    (sub_shrink hw left x a b i)
  exact ⟨h₀.1.trans h₁.1,h₁.2.trans h₀.2⟩


omit [Fintype ι] in
theorem drop_sub (_hw : ∀ i, 0 < w i) (ht : w b < w a) (left : Bool) (x : ι → ℝ) :
    Ioo (x a + offset left (w a) (w b)) (x a + offset left (w a) (w b) + w b) ⊆
      Ioo (x a) (x a + w a) := by
  apply Ioo_subset_Ioo <;> cases left <;> simp [offset] <;> linarith [_hw b]

omit [Fintype ι] in
theorem drop_disjoint (hw : ∀ i, 0 < w i) (ht : w b < w a) (hr : Row unitBase w x)
    (left : Bool) (i : ι) :
    Disjoint (Ioo (x a + offset left (w a) (w b)) (x a + offset left (w a) (w b) + w b))
      (Ioo (shrink x w left a b i) (shrink x w left a b i + cut w a b i)) := by
  by_cases hi : a = i
  · subst i
    rw [Ioo_disjoint_Ioo]
    cases left
    · apply min_le_of_right_le
      exact le_max_of_le_left (by simp [offset,shrink,start,cut])
    apply min_le_of_left_le
    exact le_max_of_le_right (by simp [offset,shrink,start])
  exact (hr.disjoint hi).mono (drop_sub hw ht _ _) (sub_shrink hw _ _ _ _ _)

omit [Fintype ι] in
theorem split_row (hw : ∀ i, 0 < w i) (hs : w b < 1) (ht : w b < w a)
    (hr : Row unitBase w x) (he : Ends left (x b) (w b)) :
    Row (trim left (w b) (hw b) hs) (cut w a b) (splitAt x w left a b) := by
  have hab : b ≠ a := fun e => ht.ne (congrArg w e)
  constructor
  · intro i
    by_cases hi : i = b
    · subst i
      have hh := hr.inside a
      simp [unitBase] at hh
      have h₀ := he.remains (hw b) hs (hw a) hh (hr.disjoint hab.symm)
      constructor <;> simp [splitAt,cut,hab] <;> cases left <;> simp [offset,trim] at h₀ ⊢ <;> linarith [h₀.1,h₀.2]
    simp only [splitAt,ite_eq_right hi]
    exact kept hw hs ht hr he hi
  intro i j h
  by_cases hi : i = b
  · subst i
    simp only [splitAt,ite_true,ite_eq_right (Ne.symm h),cut,ite_eq_right hab]
    exact drop_disjoint hw ht hr left j
  by_cases hj : j = b
  · subst j
    simp only [splitAt,ite_true,ite_eq_right hi,cut,ite_eq_right hab]
    exact (drop_disjoint hw ht hr left i).symm
  simp only [splitAt,ite_eq_right hi,ite_eq_right hj]
  exact (hr.disjoint h).mono (sub_shrink hw _ _ _ _ _) (sub_shrink hw _ _ _ _ _)

end Step
end
end IET.Chart
