module
public import Revision.ZRotate
public import Revision.ZRank

/-! Componentwise restriction to a space of solutions, including selfadjointness and positivity. -/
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

namespace Rule
variable (A : Rule Y H ι) {L : Module.End ℝ R}
def lift (h : Local Y H L) : Module.End ℝ A.sol where
  toFun x := ⟨L ∘ x.val,h.preserve x.property⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add L _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul L _ _)

theorem lift_pow (h : Local Y H L) (n : ℕ) (x : A.sol) (i : ι) :
    ((A.lift h ^ n) x).val i = (L^n) (x.val i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' L,Module.End.mul_apply,Module.End.mul_apply,← ih]
    rfl

theorem lift_poly (h : Local Y H L) (p : Polynomial ℝ) (x : A.sol) (i : ι) :
    ((Polynomial.aeval (A.lift h) p) x).val i = (Polynomial.aeval L p) (x.val i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,LinearMap.add_apply,Submodule.coe_add,Pi.add_apply,hp,hq]
  | monomial n r =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,
      Polynomial.aeval_X_pow,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,lift_pow]

theorem sum_left (h : Local Y H L) (hs : Symmetric φ L) (x y : A.sol) :
    φ.m ((A.lift h x).val ⬝ᵥ y.val) = φ.m (x.val ⬝ᵥ (A.lift h y).val) := by
  simp only [dotProduct,map_sum]
  exact sum_congr rfl fun i _ => hs _ _

theorem sum_pos (h : Local Y H L) (hp : ∀ x, 0 ≤ φ.m (L x*x)) (x : A.sol) :
    0 ≤ φ.m ((A.lift h x).val ⬝ᵥ x.val) := by
  simp only [dotProduct,map_sum]
  exact sum_nonneg fun _ _ => hp _
end Rule

end Katznelson.Lifting.Averaging.ZeroMean
end
