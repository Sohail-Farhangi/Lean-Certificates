module
public import Katznelson.Tensor

/-! The two input blocks of the band recursion. A shut gate ignores its first input and a full gate ignores its second. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

abbrev Angle := Set.Icc (0:ℝ) (π/2)
def shut : Angle := ⟨0, by constructor <;> positivity⟩
def full : Angle := ⟨π/2,by constructor <;> first | positivity | exact le_rfl⟩
abbrev Gate := Angle × Spin

def gate (r : Angle) (u v : Spin) : UnitVector (Bool × Bool) :=
  ⟨fun i => if i.1 then (Real.cos r.val : ℂ)*pixel v i.2
    else (Real.sin r.val : ℂ)*pixel u i.2,by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.false_eq_true,↓reduceIte,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_add,pixel]
    rw [add_comm (‖w v‖^2),add_comm (‖w u‖^2),Spin.unit,Spin.unit,mul_one,mul_one,
      add_comm,Real.sin_sq_add_cos_sq]⟩

theorem gate_cont : Continuous (fun p : Gate × Spin => gate p.1.1 p.1.2 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun p : Gate × Spin => if i.1 then
      (Real.cos p.1.1.val : ℂ) * pixel p.2 i.2 else
      (Real.sin p.1.1.val : ℂ) * pixel p.1.2 i.2)
  by_cases h : i.1 = true
  · simp only [h,ite_true]
    exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst.fst.subtype_val)).mul ((Tower.pixel_cont _).comp continuous_snd)
  simp only [h]
  exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst.fst.subtype_val)).mul ((Tower.pixel_cont _).comp continuous_fst.snd)

theorem gate_shut (u u' v : Spin) : gate shut u v = gate shut u' v := by
  ext i
  simp [gate,shut]

theorem gate_full (u v v' : Spin) : gate full u v = gate full u v' := by
  ext i
  simp [gate,full]

theorem gate_turn (r : Angle) (s : ℕ) (e : ℤ) (u v : Spin) :
    gate r (twist s e * u) (twist s e * v) =
      UnitVector.turn (e • root s) (gate r u v) := by
  apply Subtype.ext
  funext i
  simp only [gate,UnitVector.turn,pixel_rotate,ch,one_smul]
  split <;> exact mul_left_comm (_:ℂ) _ _

end Katznelson.Palette
end
