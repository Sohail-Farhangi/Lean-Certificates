module
public import IET.ChartOrder

/-! # Transporting the ordered rows under a winner and a loser -/

@[expose] public section
open Set
namespace IET.Chart
noncomputable section
open scoped Classical
open Step
variable {ι : Type} [Fintype ι] {w x : ι → ℝ} {i j a b : ι} {u v : List ι}

theorem Row.unique_scale {C : Base} (h : Row C w x) (hw : ∀ i, 0 < w i)
    (ha : ∀ i, i ∈ u) (hs : u.Pairwise fun i j => x i < x j) :
    ordering (fun i => C.scale (x i)) = u := by
  have h' : Row unitBase (fun i => w i/C.a) (fun i => C.scale (x i)) :=
    ⟨fun i => by simpa [unitBase] using h.bounds i, h.scaled⟩
  apply h'.unique (fun i => div_pos (hw i) C.pos) ha
  exact hs.imp fun hij => div_lt_div_of_pos_right (sub_lt_sub_right hij _) C.pos

variable {left : Bool} {C : Base}

theorem Row.win (h : Row unitBase w x) (hw : ∀ i, 0 < w i)
    (ht : w b < w a) (hp : Row C (cut w a b) (shrink x w left a b)) :
    ordering (fun i => C.scale (shrink x w left a b i)) = ordering x := by
  apply hp.unique_scale (cut_pos hw ht) (ordering_all x)
  refine (h.sorted hw).imp ?_
  intro i j hij
  have aux (k : ι) : x k ≤ shrink x w left a b k ∧ shrink x w left a b k < x k + w k := by
    by_cases hk : k = a
    · subst k; cases left <;> simp [shrink,start,hw,ht,(hw b).le]
    simp [shrink,hk,hw]
  exact (aux i).2.trans_le (hij.trans (aux j).1)

omit [Fintype ι] in
theorem insert_pair {y : ι → ℝ} {p q : ι}
    (h : (u ++ a :: v).Pairwise (fun i j => x i + w i ≤ x j))
    (hw : ∀ i, 0 < w i)
    (he : ∀ i ∈ u ++ v, y i = x i)
    (hlo : x a ≤ y p) (hmid : y p < y q) (hhi : y q < x a + w a) :
    (u ++ p :: q :: v).Pairwise (fun i j => y i < y j) := by
  rw [List.pairwise_append,List.pairwise_cons] at h
  have hu (i : ι) (hi : i ∈ u) := he i (List.mem_append_left _ hi)
  have hv (i : ι) (hi : i ∈ v) := he i (List.mem_append_right _ hi)
  rw [List.pairwise_append,List.pairwise_cons,List.pairwise_cons]
  refine ⟨h.1.imp_of_mem ?_,⟨?_,?_,h.2.1.2.imp_of_mem ?_⟩,?_⟩
  · intro i j hi hj hij
    rw [hu i hi,hu j hj]
    linarith [hw i]
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hmid
    rw [hv i hi]
    exact hmid.trans (hhi.trans_le (h.2.1.1 i hi))
  · intro i hi
    rw [hv i hi]
    exact hhi.trans_le (h.2.1.1 i hi)
  · intro i j hi hj hij
    rw [hv i hi,hv j hj]
    linarith [hw i]
  · intro i hi j hj
    rw [hu i hi]
    have hl : x i < y p := by linarith [h.2.2 i hi a (by simp), hw i]
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hl
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hl.trans hmid
    rw [hv j hj]
    exact hl.trans (hmid.trans (hhi.trans_le (h.2.1.1 j hj)))

omit [Fintype ι] in
theorem split_outside (hnd : (u ++ a :: v).Nodup) (hb : b ∉ u ++ a :: v)
    (i : ι) (hi : i ∈ u ++ v) : splitAt x w left a b i = x i := by
  have hne : i ≠ b := by
    intro e
    apply hb
    subst i
    simp at hi ⊢
    tauto
  have hna : i ≠ a := by
    intro e
    subst i
    rw [List.nodup_append,List.nodup_cons] at hnd
    exact (List.mem_append.mp hi).elim (fun h => hnd.2.2 a h a (by simp) rfl) hnd.2.1.1
  simp [splitAt,shrink,hne,hna]

theorem Row.lose_left (h : Row unitBase w x) (hw : ∀ i, 0 < w i)
    (ht : w b < w a) (hp : Row C (cut w a b) (splitAt x w true a b))
    (e : ordering x = b :: (u ++ a :: v)) :
    ordering (fun i => C.scale (splitAt x w true a b i)) = u ++ b :: a :: v := by
  have hab : a ≠ b := fun e => ht.ne (congrArg w e.symm)
  have hs := h.sorted hw
  have hn := ordering_nd x
  rw [e,List.pairwise_cons] at hs
  rw [e,List.nodup_cons] at hn
  apply hp.unique_scale (cut_pos hw ht)
  · intro i
    have hi := ordering_all x i
    rw [e] at hi
    simp at hi ⊢
    tauto
  exact insert_pair hs.2 hw (split_outside hn.2 hn.1)
    (by simp [splitAt,offset]) (by simp [splitAt,shrink,hab,offset,start,hw])
    (by simp [splitAt,shrink,hab,start,ht])

theorem Row.lose_right (h : Row unitBase w x) (hw : ∀ i, 0 < w i)
    (ht : w b < w a) (hp : Row C (cut w a b) (splitAt x w false a b))
    (e : ordering x = u ++ a :: (v ++ [b])) :
    ordering (fun i => C.scale (splitAt x w false a b i)) = u ++ a :: b :: v := by
  have hab : a ≠ b := fun e => ht.ne (congrArg w e.symm)
  have hs := h.sorted hw
  have hn := ordering_nd x
  have e' : ordering x = (u ++ a :: v) ++ [b] := by simp [e]
  rw [e',List.pairwise_append] at hs
  rw [e',List.nodup_append] at hn
  have hb : b ∉ u ++ a :: v := fun h => hn.2.2 b h b (by simp) rfl
  apply hp.unique_scale (cut_pos hw ht)
  · intro i
    have hi := ordering_all x i
    rw [e] at hi
    simp at hi ⊢
    tauto
  exact insert_pair hs.1 hw (split_outside hn.1 hb)
    (by simp [splitAt,shrink,hab,start]) (by simp [splitAt,shrink,hab,offset,start,ht])
    (by simp [splitAt,offset,hw])

end
end IET.Chart
