module
public import Katznelson.Binary

/-! The regular tetrahedron as four unnormalised linear forms.
Using coordinates ±1 avoids square roots. -/
@[expose] public section
namespace Katznelson

abbrev Vec := Fin 3 → ℝ
def UnitVec (x : Vec) := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1
def Near (x y : Vec) := ∀ j, |x j - y j| ≤ 1/16

noncomputable def score (i : Fin 4) (x : Vec) : ℝ :=
  if i = 0 then x 0 + x 1 + x 2
  else if i = 1 then x 0 - x 1 - x 2
  else if i = 2 then -x 0 + x 1 - x 2
  else -x 0 - x 1 + x 2

theorem score_cont (i : Fin 4) : Continuous (score i) := by
  unfold score
  split_ifs <;> fun_prop

theorem score_neg (i : Fin 4) (x : Vec) : score i (-x) = -score i x := by
  unfold score
  simp only [Pi.neg_apply]
  split_ifs <;> ring

theorem near_score (i : Fin 4) {x y : Vec} (h : Near x y) : score i x - score i y ≤ 3/16 := by
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  have h2 := abs_le.mp (h 2)
  unfold score
  split_ifs <;> linarith

theorem tetrahedron {x : Vec} (h : UnitVec x) : ∃ i : Fin 4, 9/16 ≤ score i x := by
  by_contra! he
  let a := score 0 x
  let b := score 1 x
  let c := score 2 x
  let d := score 3 x
  have hab : 0 < 9/16 - a := sub_pos.mpr (he 0)
  have hbb : 0 < 9/16 - b := sub_pos.mpr (he 1)
  have hcb : 0 < 9/16 - c := sub_pos.mpr (he 2)
  have hdb : 0 < 9/16 - d := sub_pos.mpr (he 3)
  have hz : a + b + c + d = 0 := by
    norm_num [a,b,c,d,score]
    ring
  have hq : a^2 + b^2 + c^2 + d^2 = 4 := by
    unfold UnitVec at h
    norm_num [a,b,c,d,score]
    linarith
  have hzz : (a+b+c+d)^2 = 0 := by rw [hz]; norm_num
  linarith only [hz,hzz,hq,mul_pos hab hbb,mul_pos hab hcb,mul_pos hab hdb,
    mul_pos hbb hcb,mul_pos hbb hdb,mul_pos hcb hdb]

end Katznelson
