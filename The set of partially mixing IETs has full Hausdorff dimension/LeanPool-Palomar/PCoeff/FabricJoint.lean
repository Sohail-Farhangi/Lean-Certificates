module

public import PCoeff.FabricPlane

/-! # Both time parameters are jointly measurable -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)

theorem mbase : Measurable (basePoint (B:=B)) := by
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ico).measurable_comp_iff.mp
  have h : Subtype.val ∘ (basePoint (B:=B)) =
      fun x : ℝ ↦ if x ∈ Ico 0 B.W then x else 0 := by
    funext x
    simp only [Function.comp_apply,basePoint]
    split <;> rfl
  rw [h]
  exact Measurable.ite measurableSet_Ico measurable_id measurable_const

theorem mput : Measurable (fun p : ℝ × ℝ ↦ B.put p.1 p.2) := by
  have := strip_std B.w
  have he (p : ℝ × ℝ) : B.put p.1 p.2 =
      B.upMap.project (B.top.symm (basePoint (B:=B) p.1),p.2) := by
    rw [put,RoofMap.Drawing.put,RoofMap.realize_coord]
    rfl
  simp_rw [he]
  exact B.up_regular.project.comp
    (((inverse_meas _ B.mtop).comp (B.mbase.comp measurable_fst)).prodMk measurable_snd)


theorem joint {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    {R : RoofMap A} (E : R.Phase ≃ X)
    (h : R.Regular) (hm : Measurable E) (hi : Measurable E.symm) :
    Measurable fun q : X × ℝ ↦ (RoofMap.realize E).flow.move q.2 q.1 := by
  simp_rw [RoofMap.realize_time]
  have ht : Measurable fun q : X × ℝ ↦
      ((E.symm q.1).val.1,(E.symm q.1).val.2 + q.2) := by
    have hu : Measurable (fun q : X × ℝ ↦ (E.symm q.1).val) := measurable_subtype_coe.comp (hi.comp measurable_fst)
    exact hu.fst.prodMk (hu.snd.add measurable_snd)
  exact hm.comp (h.project.comp ht)

theorem joint_h : Measurable fun q : B.Points × ℝ ↦ B.H.move q.2 q.1 :=
  joint B.swap B.across_regular B.mswap B.mback

theorem joint_v : Measurable fun q : B.Points × ℝ ↦ B.V.move q.2 q.1 :=
  joint (Equiv.refl B.Points) B.up_regular measurable_id measurable_id

end Sheet

end Fabric

end PMix.Fixed
