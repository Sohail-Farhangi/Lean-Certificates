module

public import PMix.TilePlane
public import PMix.ZipTravel

/-! # Borel recoding of a suspension -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

open MeasureTheory
namespace Return
variable (C : B.Rows) (D : T.Rows)


theorem mbase : Measurable (Board.Rows.basePoint (B := B)) := by
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ico).measurable_comp_iff.mp
  have h : Subtype.val ∘ (Board.Rows.basePoint (B := B)) =
      fun x : ℝ ↦ if x ∈ Ico 0 B.W then x else 0 := by
    funext x
    simp only [Function.comp_apply,Board.Rows.basePoint]
    split <;> rfl
  rw [h]
  exact Measurable.ite measurableSet_Ico measurable_id measurable_const

theorem mput : Measurable (fun p : ℝ × ℝ ↦ C.put p.1 p.2) := by
  have := strip_std B.w
  have he (p : ℝ × ℝ) : C.put p.1 p.2 =
      C.upMap.project (C.top.symm (Board.Rows.basePoint (B := B) p.1),p.2) := by
    rw [Board.Rows.put,RoofMap.Drawing.put,RoofMap.realize_coord]
    rfl
  simp_rw [he]
  exact C.up_regular.project.comp
    (((inverse_meas _ C.mtop).comp (mbase.comp measurable_fst)).prodMk measurable_snd)

theorem borel (c : ℝ) : Measurable (unwrap C D c) :=
  by
    let g (p : D.Points) := (c * (D.read p).1,c⁻¹ * (D.read p).2)
    have hg : Measurable g := (measurable_const.mul D.read_meas.fst).prodMk
      (measurable_const.mul D.read_meas.snd)
    rw [show unwrap C D c = (fun z : ℝ × ℝ ↦ C.put z.1 z.2) ∘ g from
      funext fun p ↦ unwrap_read C D p c]
    exact (mput C).comp hg

end Return
end PMix.Zip
