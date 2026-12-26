module
public import IET.ChartRaw

/-! # No equal end lengths in a minimal chart -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical
variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {L : Layout ι} {r : ι → ℝ}

def Ends (left : Bool) (x w : ℝ) := if left then x = 0 else x+w = 1

def trim (left : Bool) (t : ℝ) (ht : 0 < t) (hs : t < 1) : Base :=
  ⟨if left then t else 0, 1-t, by linarith,
    by split <;> linarith,by split <;> linarith⟩

variable {left : Bool} {x y w v : ℝ}

theorem Ends.eq (hx : Ends left x w) (hy : Ends left y v) (he : w = v) : x = y := by
  cases left <;> simp [Ends] at hx hy <;> linarith

theorem Ends.remains (hy : Ends left y v) (hp : 0 < v) (hs : v < 1) (hw : 0 < w)
    (hb : 0 ≤ x ∧ x+w ≤ 1)
    (hd : Disjoint (Ioo x (x+w)) (Ioo y (y+v))) :
    (trim left v hp hs).u ≤ x ∧ x+w ≤ (trim left v hp hs).u + (trim left v hp hs).a := by
  rw [Ioo_disjoint_Ioo, min_le_iff, le_max_iff,le_max_iff] at hd
  cases left <;> simp only [Ends,trim,Bool.false_eq_true,ite_false,ite_true] at hy ⊢ <;>
    rcases hd with (h|h)|(h|h) <;> constructor <;> linarith [hb.1,hb.2]

theorem Ends.miss (hx : Ends left x w) (hw : 0 < w) (hs : w < 1) {z : ℝ}
    (hz : z ∈ Ioo x (x+w)) : z ∉ (trim left w hw hs).J := by
  intro he
  cases left <;> simp [Ends,trim,Base.J] at hx he <;> linarith [hz.1,hz.2,he.1,he.2]

theorem Layout.complement (L : Layout ι) (a : ι) :
    ∑ j : {i : ι // i ≠ a}, L.w j.val = 1 - L.w a := by
  have h (i : ι) : i ∈ Finset.univ.erase a ↔ i ≠ a := by simp
  rw [← Finset.sum_subtype _ h,eq_sub_iff_add_eq,Finset.sum_erase_add _ _ (Finset.mem_univ a),
    L.sum]

theorem swap_width (L : Layout ι) {a b : ι} (he : L.w a = L.w b) (i : ι) :
    L.w (Equiv.swap a b i) = L.w i := by
  by_cases ha : i = a
  · rw [ha,Equiv.swap_apply_left,he]
  by_cases hb : i = b
  · rw [hb,Equiv.swap_apply_right,he]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem card_lt (a : ι) : Fintype.card {i : ι // i ≠ a} < Fintype.card ι := by
  apply Fintype.card_lt_of_injective_not_surjective (fun i : {i // i ≠ a} => i.val)
    Subtype.val_injective
  intro he
  obtain ⟨i,hi⟩ := he a
  exact i.property hi

end
end IET.Chart
