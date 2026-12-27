module
public import Revision.ZRotate

/-! Powers and real polynomials of symmetric local operators. -/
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
variable {L : Module.End ℝ R}

theorem Local.pow (h : Local Y H L) (n : ℕ) : Local Y H (L^n) := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  | succ n ih => rw [pow_succ]; exact ih.comp h

theorem Symmetric.pow (h : Symmetric φ L) (n : ℕ) : Symmetric φ (L^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ _ => rfl
  | succ n ih =>
    intro x y
    rw [pow_succ',Module.End.mul_apply,h,ih,← Module.End.mul_apply,← pow_succ,← pow_succ']

theorem Local.poly (h : Local Y H L) (p : ℝ[X]) : Local Y H (aeval L p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact ⟨fun c hc x => by simp [hp.1 c hc,hq.1 c hc,mul_add],
      fun g hg x => by simp [hp.2 _ hg,hq.2 _ hg]⟩
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,aeval_mul,aeval_C,aeval_X_pow,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul]
    exact ⟨fun c hc x => by simp [(h.pow n).1 c hc],
      fun g hg x => by simp [(h.pow n).2 _ hg]⟩

theorem Symmetric.poly (h : Symmetric φ L) (p : ℝ[X]) : Symmetric φ (aeval L p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    intro x y; simp [add_mul,mul_add,hp x y,hq x y]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,aeval_mul,aeval_C,aeval_X_pow,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul]
    intro x y; simp [h.pow n x y]

end Katznelson.Lifting.Averaging.ZeroMean
end
