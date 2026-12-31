module

public import PMix.SlideTile
public import PMix.SlideMapLimit
public import PMix.ObservationRational

/-! # Right-continuous planar realizations of the vertical flows -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

theorem read_right (p : C.Points) {t : ℝ} {q : ℕ → ℝ} (hq : ∀ j, t < q j)
    (ht : Tendsto q atTop (𝓝 t)) :
    Tendsto (fun j ↦ C.read (C.V.move (q j) p)) atTop (𝓝 (C.read (C.V.move t p))) := by
  let r := C.V.move t p
  have h₀ : Tendsto (fun j ↦ C.ht r + (q j-t)) atTop (𝓝 (C.ht r)) := by
    simpa using tendsto_const_nhds (x := C.ht r) |>.add (ht.sub_const t)
  refine (tendsto_const_nhds (x := (C.read r).1) |>.prodMk_nhds h₀).congr' ?_
  filter_upwards [h₀.eventually (gt_mem_nhds (C.ht_in r).2)] with j hj
  have hy : C.ht r + (q j-t) ∈ Ico 0 (B.r (C.label r)) :=
    ⟨add_nonneg (C.ht_in r).1 (sub_nonneg.mpr (hq j).le),hj⟩
  have he : C.V.move (q j) p = (⟨(r.val.1,C.ht r+(q j-t)),hy⟩ : C.Points) := by
    conv_lhs => rw [← add_sub_cancel t (q j),C.V.add]
    change C.V.move (q j-t) r = _
    rw [V,RoofMap.realize_time]
    exact C.upMap.project_val (⟨(r.val.1,C.ht r+(q j-t)),hy⟩ : C.Points)
  rw [he]
  rfl

omit [NeZero n] in
theorem rats_above (t : ℝ) : ∃ q : ℕ → ℚ, (∀ j, t < (q j:ℝ)) ∧
    Tendsto (fun j ↦ (q j:ℝ)) atTop (𝓝 t) := by
  choose q hl hu using fun j : ℕ ↦ exists_rat_btwn
    (show t < t + 1 / ((j:ℝ)+1) from lt_add_of_pos_right t (by positivity))
  refine ⟨q,hl,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ?_ (fun j ↦ (hl j).le) (fun j ↦ (hu j).le)⟩
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_add t

end PMix.Sectors.Board.Rows
