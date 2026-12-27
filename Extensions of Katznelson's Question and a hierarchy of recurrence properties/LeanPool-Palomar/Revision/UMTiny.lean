module
public import Revision.UMNear

/-! Local saturation under roots of a fixed order for closed matrix groups. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace

namespace MatrixSet
variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [ProperSpace E] (B : MatrixSet E)

theorem tiny (m : ℕ) (hm : 0 < m) :
    ∀ᶠ x in 𝓝 (1:E), x^m ∈ B.S → x ∈ B.S := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  have hl : Tendsto (fun x : E => (m:ℝ) • ln x) (𝓝 1) (𝓝 0) := by
    simpa only [ln_one,smul_zero] using!
      (tendsto_const_nhds (x:=(m:ℝ))).smul (ln_deriv (E:=E)).continuousAt.tendsto
  have hp : Tendsto (fun x : E => x^m) (𝓝 1) (𝓝 1) := by
    simpa using! (continuous_id.pow m).continuousAt (x:=(1:E)) |>.tendsto
  filter_upwards [hl.eventually ln_exp,hp.eventually B.local_log,exp_ln]
    with x he ht hx hh
  have he' : exp ((m:ℝ) • ln x) = x^m := by rw [Nat.cast_smul_eq_nsmul,exp_nsmul,hx]
  rw [he'] at he
  have hv := B.tangent.smul_mem (m:ℝ)⁻¹ (ht hh)
  rw [he,smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),one_smul] at hv
  simpa only [one_smul,hx] using hv 1
end MatrixSet

end Curves

end Katznelson.Expressions
end
