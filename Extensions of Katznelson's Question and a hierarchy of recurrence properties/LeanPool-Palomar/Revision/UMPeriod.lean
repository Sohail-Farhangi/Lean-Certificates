module
public import Revision.UMSpan

/-! Convergence along centered phases in any fixed tangent direction. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
theorem integer_period {v : E} (h : exp v = 1) (n : ℤ) : exp ((n:ℝ) • v) = 1 := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  have hh : exp (-v) = 1 := by
    have hm := exp_add_of_commute (Commute.refl v).neg_right
    simpa [h] using hm.symm
  rcases Int.eq_nat_or_neg n with ⟨m,rfl|rfl⟩
  · rw [Int.cast_natCast,Nat.cast_smul_eq_nsmul,exp_nsmul,h,one_pow]
  rw [Int.cast_neg,Int.cast_natCast,neg_smul,← smul_neg,Nat.cast_smul_eq_nsmul,
    exp_nsmul,hh,one_pow]

theorem per_limit {v : E} (h : exp v = 1) {f : Phase} (hf : Centered f) :
    Tendsto (fun n => exp (f n • v)) around (𝓝 1) := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  have ht := ((small_phase hf).smul (tendsto_const_nhds (x:=v))).exp
  rw [zero_smul,exp_zero] at ht
  apply ht.congr'
  filter_upwards with n
  rw [sub_smul,sub_eq_add_neg,exp_add_of_commute
    (((Commute.refl v).smul_left _).smul_right _).neg_right,
    ← neg_smul,← Int.cast_neg,integer_period h,mul_one]

namespace MatrixSet
variable (B : MatrixSet E)
theorem all_limit [FiniteDimensional ℝ E] [ProperSpace E] (hb : B.Abelian) (hr : B.Return)
    {v : E} (hv : v ∈ B.tangent) {f : Phase} (hf : Centered f) :
    Tendsto (fun n => exp (f n • v)) around (𝓝 1) := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  have hh := B.full hb hr hv
  have hs : Submodule.span ℝ B.periods ≤ B.tangent :=
    Submodule.span_le.mpr fun _ h => h.1
  clear hv
  induction hh using Submodule.span_induction generalizing f with
  | mem v hv => exact per_limit hv.2 hf
  | zero => simpa using (tendsto_const_nhds (x:=(1:E)) (f:=around))
  | add v w hv hw ih jh =>
    have ht := (ih hf).mul (jh hf)
    rw [one_mul] at ht
    apply ht.congr'
    filter_upwards with n
    rw [smul_add,exp_add_of_commute (((B.comm hb (hs hv) (hs hw)).smul_left _).smul_right _)]
  | smul c v _ ih =>
    simpa only [mul_smul,smul_comm c] using! ih (hf.scale c)

end MatrixSet

end Curves

end Katznelson.Expressions
end
