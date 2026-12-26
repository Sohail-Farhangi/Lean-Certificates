module
public import IET.ChartVolume

/-! # Inducing down to one letter does not overshoot its endpoints -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical
variable {T : ℝ → ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {L : Layout ι} {P : Layout κ} {C : Base} {r : ι → ℝ}


theorem Induction.first_letter (I : Induction L P C) (j : κ) :
    ∃ (i : ι) (w : List ι), I.word j = i::w ∧
      L.x i ≤ C.coord (P.x j) ∧ C.coord (P.x j + P.w j) ≤ L.x i + L.w i := by
  have hh : ∃ (i : ι) (w : List ι), I.word j = i::w ∧
      ∀ z ∈ P.openCell j, C.coord z ∈ L.openCell i := by
    generalize he : I.word j = v
    have hw := I.walk j
    rw [he] at hw
    cases hw with
    | single hi => exact ⟨_,_,rfl,by simpa using hi⟩
    | cons hi _ _ => exact ⟨_,_,rfl,by simpa using hi⟩
  obtain ⟨i,w,he,hr⟩ := hh
  refine ⟨i,w,he,?_⟩
  have hs : Ioo (P.x j) (P.x j + P.w j) ⊆
      Ioo (C.scale (L.x i)) (C.scale (L.x i) + L.w i / C.a) :=
    fun z hz => (C.scaled _ _ _).mpr (hr z hz)
  obtain ⟨h₁,h₂⟩ := (Ioo_subset_Ioo_iff (lt_add_of_pos_right _ (P.pos j))).mp hs
  unfold Base.scale at h₁ h₂
  rw [div_le_iff₀ C.pos] at h₁
  rw [← add_div,le_div_iff₀ C.pos] at h₂
  unfold Base.coord
  constructor <;> linarith

theorem Layout.separate {i j : ι} (hne : i ≠ j) :
    L.x i + L.w i ≤ L.x j ∨ L.x j + L.w j ≤ L.x i := by
  have hd := Ioo_disjoint_Ioo.mp (L.disjoint hne)
  rw [min_le_iff,le_max_iff,le_max_iff] at hd
  rcases hd with (h|h)|(h|h)
  · linarith [L.pos i]
  · exact Or.inl h
  · exact Or.inr h
  linarith [L.pos j]

theorem Induction.end_bound (I : Induction L P C) (i : ι) (j : κ) :
    (C.coord (P.x j) < L.x i → C.coord (P.x j + P.w j) ≤ L.x i) ∧
    (L.x i + L.w i < C.coord (P.x j + P.w j) → L.x i + L.w i ≤ C.coord (P.x j)) := by
  obtain ⟨k,_,_,h₁,h₂⟩ := I.first_letter j
  by_cases he : k = i
  · subst k; exact ⟨fun h => (h.not_ge h₁).elim,fun h => (h.not_ge h₂).elim⟩
  rcases Layout.separate (L := L) he with h|h <;> constructor <;> intro hh <;>
    linarith [L.pos i,L.pos k]

def Encloses (C : Base) (L : Layout ι) (i : ι) :=
  C.u ≤ L.x i ∧ L.x i + L.w i ≤ C.u + C.a

theorem Encloses.size {i : ι} (h : Encloses C L i) : L.w i ≤ C.a := by
  linarith [h.1,h.2]

def Outside (left : Bool) (C : Base) (L : Layout ι) (i : ι) :=
  if left then C.u < L.x i else L.x i + L.w i < C.u + C.a

theorem Encloses.outside {i : ι} (h : Encloses C L i) (hne : C.a ≠ L.w i) :
    ∃ left, Outside left C L i := by
  by_cases hl : C.u < L.x i
  · exact ⟨true,hl⟩
  exact ⟨false,show L.x i + L.w i < C.u + C.a by linarith [h.1,h.2,h.size.lt_of_ne (Ne.symm hne)]⟩

theorem Induction.preserve (I : Induction L P C) (i : ι) (j : κ)
    (h : Encloses C L i) {left : Bool} (ho : Outside left C L i)
    (he : Ends left (P.x j) (P.w j)) {t : ℝ} (ht : 0 < t) (hs : t < 1)
    (hle : t ≤ P.w j) : Encloses (C.sub (trim left t ht hs)) L i := by
  obtain ⟨ha,hb⟩ := I.end_bound i j
  have hm := mul_le_mul_of_nonneg_left hle C.pos.le
  cases left
  · change P.x j + P.w j = 1 at he
    rw [he] at hb
    simp only [Base.coord,mul_one] at hb
    have hh := hb ho
    simp only [Encloses, Base.sub, Base.coord, trim, Bool.false_eq_true,ite_false]
    constructor <;> linarith [h.1,congrArg (fun z => C.a*z) he]
  change P.x j = 0 at he
  rw [he] at ha
  simp only [Base.coord,mul_zero,add_zero,zero_add] at ha
  have hh := ha ho
  simp only [Encloses, Base.sub, Base.coord, trim, ite_true]
  constructor <;> linarith [h.2]

end
end IET.Chart
