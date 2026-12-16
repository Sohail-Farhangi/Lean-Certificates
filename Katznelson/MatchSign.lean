module
public import Katznelson.MatchWall
public import Katznelson.GateLabel

/-! Signed coordinate forms are separated by a single quaternion. Their differences vanish on Haar null sets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

open Palette

def direction (a : Label) : ℍ →ₗ[ℝ] ℝ where
  toFun q := signed q a
  map_add' x y := by
    rcases a with ⟨⟨i,j⟩,s⟩
    cases i <;> cases j <;> cases s <;> simp [signed,coord,neg_add_rev,add_comm]
  map_smul' t x := by
    rcases a with ⟨⟨i,j⟩,s⟩
    cases i <;> cases j <;> cases s <;> simp [signed,coord]

theorem sign_sep : Function.Injective (signed ⟨1,2,3,4⟩) := by
  rintro ⟨⟨i,j⟩,s⟩ ⟨⟨u,v⟩,t⟩
  cases i <;> cases j <;> cases s <;> cases u <;> cases v <;> cases t <;>
    norm_num [signed,coord]

theorem tie_null {a b : Label} (hne : a ≠ b) :
    law {x : Spin | signed x.val a = signed x.val b} = 0 := by
  refine measure_mono_null ?_ (flat_null (direction a - direction b) ⟨⟨1,2,3,4⟩,
    sub_ne_zero.mpr (fun he => hne (sign_sep he))⟩)
  exact fun _ he => sub_eq_zero.mpr he

theorem sign_bound (a : Label) (p q : Spin) :
    signed p.val a - signed q.val a ≤ dist p q := by
  change direction a p.val - direction a q.val ≤ dist p.val q.val
  rw [← map_sub,dist_eq_norm]
  exact narrow _ _

end Katznelson.Pairing
end
