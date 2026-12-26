module
public import IET.ChartAccelerate
public import Mathlib.Data.List.Sort

/-! # Reading the two rows of a chart from their left endpoints -/

@[expose] public section
open Set
namespace IET.Chart
noncomputable section
open scoped Classical
open Step
variable {ι : Type} [Fintype ι] {w x : ι → ℝ} {i j a b : ι} {u v : List ι}

def ordering (x : ι → ℝ) : List ι :=
  (Finset.univ : Finset ι).toList.mergeSort (fun i j => decide (x i ≤ x j))

theorem ordering_perm (x : ι → ℝ) : (ordering x).Perm Finset.univ.toList :=
  List.mergeSort_perm _ _

theorem ordering_nd (x : ι → ℝ) : (ordering x).Nodup :=
  (ordering_perm x).symm.nodup Finset.univ.nodup_toList

theorem ordering_all (x : ι → ℝ) (i : ι) : i ∈ ordering x :=
  (ordering_perm x).mem_iff.mpr (by simp)

theorem ordering_le (x : ι → ℝ) :
    (ordering x).Pairwise fun i j => x i ≤ x j := by
  let cmp (i j : ι) := decide (x i ≤ x j)
  have h := List.pairwise_mergeSort (le := cmp)
    (by simp [cmp]; exact fun _ _ _ => le_trans)
    (by intro i j; simp [cmp, le_total]) (Finset.univ : Finset ι).toList
  simpa only [ordering,cmp,decide_eq_true_eq] using h

variable {C : Base}

omit [Fintype ι] in
theorem Row.gap (h : Row C w x) (hw : ∀ i, 0 < w i)
    (hn : i ≠ j) (hx : x i ≤ x j) : x i + w i ≤ x j := by
  have hd := h.disjoint hn
  dsimp only at hd
  rw [Ioo_disjoint_Ioo,min_le_iff,le_max_iff,le_max_iff] at hd
  rcases hd with (h|h)|(h|h) <;> linarith [hw i,hw j]

theorem Row.sorted (h : Row C w x) (hw : ∀ i, 0 < w i) :
    (ordering x).Pairwise fun i j => x i + w i ≤ x j :=
  ((ordering_le x).and (ordering_nd x)).imp fun p => h.gap hw p.2 p.1

theorem Row.unique (h : Row C w x) (hw : ∀ i, 0 < w i)
    (ha : ∀ i, i ∈ u) (hs : u.Pairwise fun i j => x i < x j) : ordering x = u := by
  have hnd : u.Nodup := hs.imp (fun hij e => hij.ne (congrArg x e))
  apply List.Perm.eq_of_pairwise _ (ordering_le x) (hs.imp fun hij => hij.le)
    ((List.perm_ext_iff_of_nodup (ordering_nd x) hnd).mpr
      fun i => iff_of_true (ordering_all x i) (ha i))
  intro i j _ _ hij hji
  by_contra hn
  linarith [h.gap hw hn hij,hw i]

theorem Row.first (h : Row unitBase w x) (hw : ∀ i, 0 < w i)
    (ha : Ends true (x a) (w a)) : ∃ t, ordering x = a :: t := by
  obtain ⟨s,t,e⟩ := List.append_of_mem (ordering_all x a)
  have hs := h.sorted hw
  rw [e,List.pairwise_append] at hs
  have : s = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro i hi
    have hb : 0 ≤ x i := (h.inside i).1
    change x a = 0 at ha
    linarith [hs.2.2 i hi a (by simp),hw i]
  exact ⟨t, by rw [e,this,List.nil_append]⟩

theorem Row.last (h : Row unitBase w x) (hw : ∀ i, 0 < w i)
    (ha : Ends false (x a) (w a)) : ∃ t, ordering x = t ++ [a] := by
  obtain ⟨s,t,e⟩ := List.append_of_mem (ordering_all x a)
  have hs := h.sorted hw
  rw [e,List.pairwise_append,List.pairwise_cons] at hs
  have : t = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro i hi
    have hb : x i + w i ≤ 0 + 1 := (h.inside i).2
    change x a + w a = 1 at ha
    linarith [hs.2.1.1 i hi,hw i]
  exact ⟨s, by rw [e,this]⟩

end
end IET.Chart
