module
public import Revision.ZPowers
public import Revision.ZFrame

/-! Conjugation of a rank sum and preservation of its generating space under polynomial calculus. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
open Polynomial
namespace Base
variable (Y : Base φ)

theorem switch {L : Module.End ℝ R} (h : Local Y H L) (hs : Symmetric φ L) (x y : R) :
    Y.e (L x*y) = Y.e (x*L y) := by
  apply Y.test_unique (Y.mem _)
  intro c hc
  rw [← Y.tested _ c hc,mul_assoc,mul_assoc x,hs x (y*c),mul_comm y c,
    h.1 _ hc,mul_comm c]

theorem new_kernel {L : Module.End ℝ R} (h : Local Y H L) (hs : Symmetric φ L)
    (u : ι → R) (x : R) : Y.K (L ∘ u) (L ∘ u) x = L (Y.K u u (L x)) := by
  simp only [K,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,map_sum]
  apply sum_congr rfl
  intro i _
  rw [Y.switch h hs,mul_comm (u i) (Y.e _),h.1 _ (Y.mem _),mul_comm]

theorem poly_block (u : ι → R) {x : R} (hx : x ∈ Y.block u) (p : ℝ[X]) :
    aeval (Y.K u u) p x ∈ Y.block u := by
  induction p using Polynomial.induction_on' with
  | add p q h k =>
    rw [map_add,LinearMap.add_apply]
    exact (Y.block u).add_mem h k
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,aeval_mul,aeval_C,aeval_X_pow,
      Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,LinearMap.smul_apply]
    apply (Y.block u).smul_mem
    cases n with
    | zero => simpa using hx
    | succ n =>
      rw [pow_succ',Module.End.mul_apply]
      exact Y.in_K _ _ _
end Base

end Katznelson.Lifting.Averaging.ZeroMean
end
