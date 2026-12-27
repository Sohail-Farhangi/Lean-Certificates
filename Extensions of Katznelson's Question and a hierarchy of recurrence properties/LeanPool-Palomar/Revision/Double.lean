module
public import Revision.Speeds

/-! Joining two phase signals equivariantly, with error independent of their radii. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


open UnitVector

def pair (t : Time) (p q : Spin) : CS 4 :=
  ⟨![(Real.sqrt (1-t.val) : ℂ)*z p,(Real.sqrt (1-t.val) : ℂ)*w p,
    (Real.sqrt t.val : ℂ)*z q,(Real.sqrt t.val : ℂ)*w q],by
    rw [Fin.sum_univ_four]
    change ‖(Real.sqrt (1-t.val) : ℂ)*z p‖^2 + ‖(Real.sqrt (1-t.val) : ℂ)*w p‖^2 +
      ‖(Real.sqrt t.val : ℂ)*z q‖^2 + ‖(Real.sqrt t.val : ℂ)*w q‖^2 = _
    simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt t.property.1,Real.sq_sqrt (sub_nonneg.mpr t.property.2)]
    nlinarith [congrArg (fun u => (1-t.val)*u) (unit p),
      congrArg (fun u => t.val*u) (unit q)]⟩

theorem pair_cont : Continuous (fun x : Time × Spin × Spin => pair x.1 x.2.1 x.2.2) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  have hz := z_cont
  have hw := w_cont
  fin_cases i <;> simp [pair] <;> apply Continuous.mul <;>
    first | exact hz.comp (by fun_prop) | exact hw.comp (by fun_prop) | fun_prop

theorem pair_zero (p q r : Spin) : pair 0 p q = pair 0 p r := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [pair]

theorem pair_one (p q r : Spin) : pair 1 p q = pair 1 r q := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [pair]

theorem pair_equiv (a : Torus) (t : Time) (p q : Spin) :
    pair t (rot a * p) (rot a * q) = turn a (pair t p q) := by
  apply Subtype.ext; funext i
  fin_cases i <;> simp [pair,turn,z_rot,w_rot] <;> ring

end Katznelson.Sampler
end
