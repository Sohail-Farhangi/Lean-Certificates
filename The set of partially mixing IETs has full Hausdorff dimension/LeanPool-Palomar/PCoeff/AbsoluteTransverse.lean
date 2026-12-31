module

public import PMix.SecondLower
public import PCoeff.Skew

/-! # An independent transverse row in dimension at least three -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


open PMix.Wedge

theorem transverse_all (hk : 3 ≤ k) (J : Square k) : Transverse J := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  let c : Fin k := ⟨2,by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b] at this
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; simp [b,c] at this
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; simp [a,c] at this
  let x : Row k := Pi.single a 1
  let y : Row k := Pi.single b 1
  by_cases h : pair J x 1 = 0
  · refine ⟨x,fun he ↦ ?_,h⟩
    have ht := congrFun (congrFun he a) b
    simp [cross,x,hab.symm] at ht
  let t := pair J y 1 / pair J x 1
  refine ⟨y - t • x,?_,?_⟩
  · intro he
    have ht := congrFun (congrFun he b) c
    simp [cross,x,y,hab.symm,hbc.symm,hac.symm] at ht
  rw [pair,sub_vecMul,smul_vecMul,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ (pair J y 1) h).symm

end Absolute

end PMix.Fixed
