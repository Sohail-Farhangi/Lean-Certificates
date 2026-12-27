module
public import Revision.TheoremA

/-! Reversing a translation leaves the nilsystem class unchanged. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised.PolynomialReturns
open Finset
open Set Filter Topology Function
open TopologicalSpace

open NilBohr Arithmetic NilSystems Polynomial

variable {Y : Type} [TopologicalSpace Y] {T : Y ≃ₜ Y}

theorem inverse (h : IsNil Y T) : IsNil Y T⁻¹ := by
  obtain ⟨M,e,he⟩ := h
  refine ⟨{M with g := M.g⁻¹},e,fun x => ?_⟩
  change e (T.symm x) = M.g⁻¹ • e x
  have hx := he (T.symm x)
  rw [T.apply_symm_apply] at hx
  exact (eq_inv_smul_iff.mpr hx.symm)

theorem rev (T : Y ≃ₜ Y) (n : ℕ) (y : Y) :
    (T ^ (-(n:ℤ))) y = ((T⁻¹ : Y ≃ₜ Y) : Y → Y)^[n] y := by
  rw [← Paper.at_nat]
  change _ = (T⁻¹ ^ (n:ℤ)) y
  rw [zpow_neg,inv_zpow]


end Katznelson.Revised.PolynomialReturns
end
