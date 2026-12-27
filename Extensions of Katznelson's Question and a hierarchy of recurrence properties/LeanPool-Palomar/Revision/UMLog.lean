module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Revision.UADual

/-! A local inverse and the exponential limit of small increments in a real Banach algebra. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace
variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

def simple : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E

theorem chart : HasStrictFDerivAt exp ((simple (E:=E)) : E →L[ℝ] E) 0 :=
  hasStrictFDerivAt_exp_zero

def ln : E → E := chart.localInverse (exp : E → E) simple 0

theorem ln_one : ln (1:E) = 0 := by
  rw [← exp_zero]
  exact chart.localInverse_apply_image

theorem ln_deriv : HasFDerivAt ln (1 : E →L[ℝ] E) 1 := by
  rw [← exp_zero (𝔸:=E)]
  have h := HasStrictFDerivAt.to_localInverse (f':=simple (E:=E)) (chart (E:=E))
  exact h.hasFDerivAt

theorem ln_exp : ∀ᶠ v : E in 𝓝 0, ln (exp v) = v :=
  chart.eventually_left_inverse

theorem exp_ln : ∀ᶠ x : E in 𝓝 1, exp (ln x) = x := by
  rw [← exp_zero]
  exact chart.eventually_right_inverse

theorem curve_power {f : ℝ → E} {v : E} (hf : f 0 = 1) (hd : HasDerivAt f v 0) :
    Tendsto (fun n : ℕ => (f (n:ℝ)⁻¹)^n) atTop (𝓝 (exp v)) := by
  have h : HasFDerivAt ln (1 : E →L[ℝ] E) (f 0) := hf.symm ▸ ln_deriv
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] (0:ℝ)) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
      (nhdsWithin_mono _ (fun _ hx => ne_of_gt hx))
  have hv : Tendsto (fun n : ℕ => (n:ℝ) • ln (f (n:ℝ)⁻¹)) atTop (𝓝 v) := by
    simpa only [Function.comp_def,inv_inv,zero_add,hf,ln_one,sub_zero,
      one_apply_eq_self] using ((h.comp_hasDerivAt 0 hd).tendsto_slope_zero.comp ht)
  have hz : Tendsto (fun n : ℕ => f (n:ℝ)⁻¹) atTop (𝓝 1) := by
    rw [← hf]; exact hd.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  apply hv.exp.congr'
  filter_upwards [hz.eventually exp_ln] with n he
  rw [Nat.cast_smul_eq_nsmul,exp_nsmul,he]


structure MatrixSet (E : Type) [NormedRing E] where
  S : Set E
  closed : IsClosed S
  one : 1 ∈ S
  mul : ∀ {x y}, x ∈ S → y ∈ S → x*y ∈ S
  inv : ∀ x ∈ S, ∃ y ∈ S, y*x = 1

namespace MatrixSet
variable (B : MatrixSet E)

omit [NormedAlgebra ℝ E] [CompleteSpace E] in
theorem power {x : E} (hx : x ∈ B.S) (n : ℕ) : x^n ∈ B.S := by
  induction n with
  | zero => rw [pow_zero]; exact B.one
  | succ n ih => rw [pow_succ]; exact B.mul ih hx

theorem generate {f : ℝ → E} {v : E} (hf : f 0 = 1) (hd : HasDerivAt f v 0)
    (hh : ∀ t, f t ∈ B.S) : exp v ∈ B.S :=
  B.closed.mem_of_tendsto (curve_power hf hd) (Eventually.of_forall fun n => B.power (hh _) n)

theorem dexp (v : E) : HasDerivAt (fun t : ℝ => exp (t • v)) v 0 := by
  have he : HasFDerivAt exp (1 : E →L[ℝ] E) ((0:ℝ) • v) := by
    rw [zero_smul]; exact hasFDerivAt_exp_zero
  simpa only [comp_def,one_apply_eq_self,one_smul] using
    (he.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).smul_const v))

def tangent : Submodule ℝ E where
  carrier := {v | ∀ t : ℝ, exp (t • v) ∈ B.S}
  zero_mem' t := by simpa using B.one
  add_mem' := by
    intro x y hx hy t
    rw [smul_add]
    have hd : HasDerivAt (fun s : ℝ => exp (s • t • x)*exp (s • t • y))
        (t • x + t • y) 0 := by
      simpa only [zero_smul,exp_zero,mul_one,one_mul] using!
        (dexp (t • x)).mul (dexp (t • y))
    exact B.generate (by simp) hd (fun s => by
      rw [smul_smul,smul_smul]; exact B.mul (hx _) (hy _))
  smul_mem' c x hx t := by rw [smul_smul]; exact hx _

end MatrixSet

end Curves

end Katznelson.Expressions
end
