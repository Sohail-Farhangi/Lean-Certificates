module

public import IET.LocalLayout
public import IET.ChartInduction
public import IET.LocalGeometry

/-!
# A finite itinerary of the limiting exchange is its actual first return
-/

@[expose] public section
noncomputable section

namespace IET.Chart

open Filter MeasureTheory Set IET.Compress IET.Return
open scoped Topology Function

variable {ι κ : Type} [Fintype ι] [Fintype κ] {L : Layout ι} {P : Layout κ}
  {C : Base} {s : Set ℝ} {w : List ι} {u z : ℝ}

theorem Layout.regular_at {i : ι} (h : z ∈ L.src i) : Regular 0 1 L.map z := by
  refine ⟨L.src_sub i h, L.shift i, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds h] with y hy using L.on_src (i := i) hy

theorem Layout.regular_full (L : Layout ι) : ∀ᵐ y ∂uniform, Regular 0 1 L.map y := by
  filter_upwards [L.cover] with y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  exact Layout.regular_at hi

namespace Walk

theorem nonzero (hw : Walk L C s u w) : 0 < w.length := by
  cases hw <;> simp

theorem label_at (hw : Walk L C s u w) (hz : z ∈ s) (l : Fin w.length) :
    L.map^[l.val] (C.coord z + u) ∈ L.src (w.get l) := by
  induction hw with
  | single inside =>
    have he : l.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l.isLt)
    obtain ⟨l,hl⟩ := l
    change l = 0 at he
    subst l
    exact inside _ hz
  | cons inside _ _ ih =>
    obtain ⟨l,hl⟩ := l
    cases l with
    | zero => exact inside _ hz
    | succ l =>
      rw [Function.iterate_succ_apply, L.on_src (inside _ hz), add_assoc]
      exact ih ⟨l,Nat.lt_of_succ_lt_succ hl⟩

theorem avoids_at (hw : Walk L C s u w) (hz : z ∈ s) (l : ℕ) (hl : 0 < l)
    (hl' : l < w.length) : L.map^[l] (C.coord z + u) ∉ C.J := by
  induction hw generalizing l with
  | single => simp at hl'; omega
  | cons inside skip _ ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    rw [Function.iterate_succ_apply, L.on_src (inside _ hz), add_assoc]
    rcases k.eq_zero_or_pos with h|h
    · subst k
      exact skip _ hz
    · exact ih k h (Nat.lt_of_succ_lt_succ hl')

theorem translation_at (hw : Walk L C s u w) (hz : z ∈ s) (l : ℕ) (hl : l ≤ w.length) :
    L.map^[l] (C.coord z + u) = C.coord z + (u + cost L.shift (w.take l)) := by
  induction hw generalizing l with
  | single inside =>
    simp at hl
    interval_cases l
    · simp
    · rw [Function.iterate_one, L.on_src (inside _ hz)]
      simp [Layout.shift, add_assoc]
  | cons inside _ _ ih =>
    cases l with
    | zero => simp
    | succ l =>
      unfold Layout.shift at ih
      rw [Function.iterate_succ_apply, L.on_src (inside _ hz), add_assoc,
        ih l (Nat.le_of_succ_le_succ hl)]
      simp [add_assoc, Layout.shift]
      rfl

end Walk

namespace Induction

variable (I : Induction L P C)

theorem trace (j : κ) (l : Fin (I.word j).length) (hz : z ∈ P.src j) :
    L.map^[l.val] (C.coord z) ∈ L.src ((I.word j).get l) := by
  simpa only [add_zero] using (I.walk j).label_at hz l

theorem offsets (j : κ) (l : ℕ) (hl : l ≤ (I.word j).length) (hz : z ∈ P.src j) :
    L.map^[l] (C.coord z) = C.coord z + cost L.shift ((I.word j).take l) := by
  simpa only [add_zero, zero_add] using (I.walk j).translation_at hz l hl

theorem first_return (j : κ) (hz : z ∈ P.src j) :
    First 0 1 L.map C.J (C.coord z) (I.word j).length := by
  refine ⟨⟨?_,?_,?_⟩,(I.walk j).nonzero,?_⟩
  · obtain ⟨h₁,h₂⟩ := P.src_sub j hz
    unfold Base.coord Base.J
    exact ⟨lt_add_of_pos_right _ (mul_pos C.pos h₁),
      add_lt_add_right (mul_lt_of_lt_one_right C.pos h₂) _⟩
  · exact fun l hl => Layout.regular_at (I.trace j ⟨l,hl⟩ hz)
  · intro l hl hl'
    simpa only [add_zero] using (I.walk j).avoids_at hz l hl hl'
  · rw [I.offsets j _ le_rfl hz, List.take_length]
    exact I.landing j z hz

/-- Each open level carries the full original coordinate parameterization. -/
def level (_I : Induction L P C) (j : κ) (l : ℕ) := L.map^[l] '' (C.coord '' P.src j)

theorem level_zero (j : κ) : I.level j 0 = C.coord '' P.src j := by simp [level]

theorem level_eq (j : κ) (l : ℕ) (hl : l ≤ (I.word j).length) :
    I.level j l = Local.affine C.a (C.u + cost L.shift ((I.word j).take l)) '' P.src j := by
  rw [level, image_image]
  apply Set.image_congr
  intro x hx
  rw [I.offsets j l hl hx]
  unfold Local.affine Base.coord
  ring

theorem level_label (j : κ) (l : Fin (I.word j).length) :
    I.level j l.val ⊆ L.src ((I.word j).get l) := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact I.trace j l hz

theorem level_meas (j : κ) (l : ℕ) (hl : l ≤ (I.word j).length) :
    MeasurableSet (I.level j l) := by
  rw [I.level_eq j l hl]
  exact (Local.affine_measurable C.pos _).measurableSet_image.mpr (P.src_meas _)

theorem level_mass (j : κ) (l : ℕ) (hl : l < (I.word j).length) :
    uniform.real (I.level j l) = C.a * P.w j := by
  have hm : I.level j l ⊆ Ioo (0 : ℝ) 1 :=
    (I.level_label j ⟨l,hl⟩).trans (L.src_sub _)
  rw [I.level_eq j l hl.le] at hm ⊢
  rw [← P.src_length]
  exact (Local.Piece.affine C.pos (P.src_meas j) (P.src_sub j)
    (mapsTo_iff_image_subset.mpr hm)).mass

end Induction

end IET.Chart

end
