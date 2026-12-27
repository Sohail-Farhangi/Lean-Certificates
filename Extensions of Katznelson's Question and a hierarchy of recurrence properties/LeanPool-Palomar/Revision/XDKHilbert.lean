module
public import Revision.XDKBessel

/-! Indicators with unit weights, in the real Hilbert space of complex-valued L² functions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

open Lifting
variable (Z : Process)
def vec {A : Set Z.Y} (ha : MeasurableSet A) (z : ℂ) : Lp ℂ 2 Z.μ :=
  indicatorConstLp 2 ha (measure_ne_top _ _) z

theorem vec_pair {A B : Set Z.Y} (ha : MeasurableSet A) (hb : MeasurableSet B) (x y : ℂ) :
    ⟪vec Z ha x, vec Z hb y⟫ = Z.μ.real (A ∩ B) * (y * conj x).re := by
  rw [vec,vec,L2.inner_indicatorConstLp_indicatorConstLp,smul_eq_mul,
    real_inner_eq_re_inner ℂ]
  rfl

theorem vec_norm {A : Set Z.Y} (ha : MeasurableSet A) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖vec Z ha z‖ ≤ 1 := by
  have e := vec_pair Z ha ha z z
  rw [real_inner_self_eq_norm_sq,inter_self,Complex.mul_conj,Complex.ofReal_re,
    ← Complex.sq_norm,hz,one_pow,mul_one] at e
  have h : Z.μ.real A ≤ 1 := by simp
  nlinarith

end Katznelson.Steps.Bands
end
