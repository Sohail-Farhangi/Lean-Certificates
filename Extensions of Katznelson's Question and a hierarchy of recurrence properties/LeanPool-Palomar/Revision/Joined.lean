module
public import Revision.Special
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! The argument of a unitary matrix is continuous on its finite spectrum. Adapted from Mathlib's expUnitary_argSelfAdjoint (no norm cutoff). -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Complex Metric NormedSpace selfAdjoint Unitary
open scoped Matrix.Norms.L2Operator

theorem joined_matrix {q : ℕ} (u : unitary (Mat q)) : Joined (1 : unitary (Mat q)) u := by
  have eq : expUnitary (argSelfAdjoint u) = u := by
    apply Subtype.ext
    have : ContinuousOn arg (spectrum ℂ (u : Mat q)) :=
      (u.val.finite_spectrum).continuousOn _
    rw [expUnitary_coe, argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
      ← cfc_comp_smul .., ← cfc_comp' ..]
    conv_rhs => rw [← cfc_id' ℂ (u : Mat q)]
    congr! 1 with y hy
    have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hy
    have : I * y.arg = log y :=
      Complex.ext (by simp [log_re, hy₁]) (by simp [log_im])
    simpa [← exp_eq_exp_ℂ, this] using exp_log (by aesop)
  exact eq ▸ joined_one_expUnitary (argSelfAdjoint u)

end Katznelson.CentralShift
end
