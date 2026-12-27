module
public import Revision.ZTranslate
public import Revision.ADCollision

/-! Affine reindexings of polynomial paths. The hypotheses record the composition law and joint ergodicity at the origin. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R}
structure Drift (φ : State R) where
  a : Poly → ℤ → Sym R
  zero : a 0 0 = 1
  mul : ∀ u t v s, a u t * a v s = a (u + taylor t v) (t+s)
  preserves : ∀ u t x, φ.m (a u t x) = φ.m x
  erg : ∀ x : R, (∀ c t : ℤ, a (C c) t x = x) → x = algebraMap ℝ R (φ.m x)
namespace Drift
variable (F : Drift φ)
theorem inv (u : Poly) (t : ℤ) :
    (F.a u t)⁻¹ = F.a (-taylor (-t) u) (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [F.mul,map_neg,taylor_taylor,add_neg_cancel,taylor_zero,add_neg_cancel,F.zero]

def group (i : ℕ) (p : Poly) : Acts R :=
  {g | ∃ u t, (u + taylor t p - p).natDegree ≤ i ∧ g = F.a u t}

def move (p : Poly) (t : ℤ) := F.a (p - taylor t p) t

theorem move_mem (i : ℕ) (p : Poly) (t : ℤ) : F.move p t ∈ F.group i p :=
  ⟨_,t,by rw [sub_add_cancel,sub_self,natDegree_zero]; omega,rfl⟩

theorem move_mul (p : Poly) (t s : ℤ) : F.move p t * F.move p s = F.move p (t+s) := by
  unfold move
  rw [F.mul,map_sub,taylor_taylor,sub_add_sub_cancel]
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
