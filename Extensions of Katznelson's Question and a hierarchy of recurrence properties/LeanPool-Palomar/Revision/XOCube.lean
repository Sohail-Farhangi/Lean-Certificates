module
public import Katznelson.OddZero
public import Katznelson.GateTurn

/-! An odd parametrization of the unit quaternions on the cubical three-sphere. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised.Antipodes
open Finset
open Set Filter Topology Function
open TopologicalSpace

open scoped Quaternion
open Cubical Spin

def realFour : Cubical.Space 3 →ₗ[ℝ] ℍ where
  toFun x := ⟨x 0,x 1,x 2,x 3⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev S := Metric.sphere (0 : Cubical.Space 3) 1

theorem nonzero {x : Cubical.Space 3} (hx : x ∈ S) : realFour x ≠ 0 := by
  intro he
  have h : x = 0 := by
    have ha := congrArg (fun q : ℍ => q.re) he
    have hb := congrArg (fun q : ℍ => q.imI) he
    have hc := congrArg (fun q : ℍ => q.imJ) he
    have hd := congrArg (fun q : ℍ => q.imK) he
    change x 0 = 0 at ha
    change x 1 = 0 at hb
    change x 2 = 0 at hc
    change x 3 = 0 at hd
    funext i; fin_cases i <;> assumption
  simp [S,h] at hx

open Classical in
def lift (x : Cubical.Space 3) : Spin :=
  if h : realFour x = 0 then 1
  else ⟨‖realFour x‖⁻¹ • realFour x,by simp [norm_smul,h]⟩

theorem val {x : Cubical.Space 3} (h : realFour x ≠ 0) :
    (lift x).val = ‖realFour x‖⁻¹ • realFour x := by simp [lift,h]

theorem odd {x : Cubical.Space 3} (hx : x ∈ S) :
    lift (-x) = rot (root 2) * lift x := by
  have hh : rot (root 2) * lift x = -lift x := by
    apply Subtype.ext
    have he := Palette.half
    simp only [ch,one_zsmul] at he
    change ((AddCircle.toCircle (root 2) : ℂ) : ℍ) * (lift x).val = -(lift x).val
    rw [he,show ((-1:ℂ):ℍ) = -1 by ext <;> simp,neg_one_mul]
  rw [hh]
  apply Subtype.ext
  change (lift (-x)).val = -(lift x).val
  rw [val (by rw [map_neg]; exact neg_ne_zero.mpr (nonzero hx)),val (nonzero hx),
    map_neg,norm_neg,smul_neg]

theorem cont : ContinuousOn lift S := by
  have hc : Continuous realFour := realFour.continuous_of_finiteDimensional
  apply IsInducing.subtypeVal.continuousOn_iff.mpr
  apply ContinuousOn.congr _ (fun _ hx => val (nonzero hx))
  exact (hc.norm.continuousOn.inv₀ (fun _ hx => norm_ne_zero_iff.mpr (nonzero hx))).smul
    hc.continuousOn


end Katznelson.Revised.Antipodes
end
