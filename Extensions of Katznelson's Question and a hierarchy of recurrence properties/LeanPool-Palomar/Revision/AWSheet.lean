module
public import Revision.AWAdjoint
public import Revision.AWMSum

/-! The real Gram matrix of disk-valued fields. Positivity is checked before averaging over the hidden variables. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh

abbrev Field (Z : Process) := Key → Disk Z
variable {Z : Process}

def gram (M : Mean Key) (a c : Field Z) := M.E fun x => ⟪(a x).vec,(c x).vec⟫

theorem gramB (a c : Field Z) : Bnd (fun x => ⟪(a x).vec,(c x).vec⟫) :=
  ⟨1,fun _ => Disk.ip_bound _ _⟩

variable (M : Mean Key) (a c : Field Z)

theorem gram_le : |gram M a c| ≤ 1 := M.bound (c:=1) fun _ => Disk.ip_bound _ _

theorem gram_symm : gram M a c = gram M c a := by
  apply congrArg M.E
  funext x
  exact real_inner_comm _ _

theorem gram_nonneg : 0 ≤ gram M a a := by
  refine (M.const 0).symm.trans_le (M.mono (Bnd.const _) (gramB a a) fun x => ?_)
  exact real_inner_self_nonneg

theorem gram_test {r : ℝ} (hr : 0 < r) :
    2*r*gram M a c ≤ gram M a a + r^2 := by
  have h : ∀ x, 2*r*⟪(a x).vec,(c x).vec⟫ ≤ ⟪(a x).vec,(a x).vec⟫ + r^2 := by
    intro x
    have ht := sq_nonneg (‖(a x).vec - r • (c x).vec‖)
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr,mul_pow] at ht
    rw [real_inner_self_eq_norm_sq]
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (c x).unit 2)
      (sq_nonneg r)
    nlinarith
  have ht := M.mono ((gramB a c).scale (2*r)) ((gramB a a).add (Bnd.const (r^2))) h
  rw [M.scale (gramB a c),M.add (gramB a a) (Bnd.const _),M.const] at ht
  exact ht

end Walsh

end Katznelson.Lifting.Averaging
end
