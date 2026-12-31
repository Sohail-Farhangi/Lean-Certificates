module

public import PMix.PeriodCorrect

/-! # The corrected displacement on a countable set of heights -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem mdx : Measurable C.dx :=
  (C.read_meas.fst.comp measurable_snd).sub (C.read_meas.fst.comp measurable_fst)

theorem mdy : Measurable C.dy :=
  (C.read_meas.snd.comp measurable_snd).sub (C.read_meas.snd.comp measurable_fst)

theorem correction_meas {ν : Measure C.Pair} {D : Set ℝ} (hD : D.Countable)
    (hd : ∀ᵐ p ∂ν, C.dy p ∈ D) : AEMeasurable C.correction ν := by
  have := hD.to_subtype
  obtain ⟨f,hf,he⟩ := (MeasurableEmbedding.subtype_coe hD.measurableSet).exists_measurable_extend
    (measurable_of_countable (fun z : D ↦ Period.potential B.r B.v z.val)) (fun _ ↦ ⟨0⟩)
  refine ⟨_,C.mdx.sub (hf.comp C.mdy),?_⟩
  filter_upwards [hd] with p hp
  exact congrArg (C.dx p - ·) (congrFun he (⟨_,hp⟩ : D)).symm

end Rows
end Board
end PMix.Sectors
