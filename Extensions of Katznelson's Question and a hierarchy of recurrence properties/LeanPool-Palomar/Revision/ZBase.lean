module
public import Revision.ZState

/-! Expectation onto the base and the conditional pairing identities needed for the argument. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R]

structure Base (φ : State R) where
  S : Subalgebra ℝ R
  e : R →ₗ[ℝ] R
  mem : ∀ x, e x ∈ S
  fix : ∀ x ∈ S, e x = x
  pull : ∀ a ∈ S, ∀ x, e (a*x) = a * e x
  total : ∀ x, φ.m (e x) = φ.m x

namespace Base
variable {φ : State R} (Y : Base φ)

theorem idemp (x : R) : Y.e (Y.e x) = Y.e x := Y.fix _ (Y.mem x)
theorem pull' (b : R) (hb : b ∈ Y.S) (a : R) : Y.e (a*b) = Y.e a * b := by
  rw [mul_comm,Y.pull _ hb,mul_comm]

theorem tested (a b : R) (hb : b ∈ Y.S) : φ.m (a*b) = φ.m (Y.e a*b) := by
  rw [← Y.pull' _ hb,Y.total]

theorem trivial_iff (a : R) :
    Y.e a = 0 ↔ ∀ c ∈ Y.S, φ.m (a*c) = 0 := by
  constructor
  · intro h c hc; rw [Y.tested _ c hc,h,zero_mul,map_zero]
  intro h
  apply φ.separate
  rw [← Y.tested _ _ (Y.mem a)]
  exact h _ (Y.mem a)

theorem test_unique {a b : R} (hb : b ∈ Y.S)
    (hh : ∀ c ∈ Y.S, φ.m (a*c) = φ.m (b*c)) : Y.e a = b := by
  have he : Y.e (a-b) = 0 := (Y.trivial_iff _).mpr (fun c hc => by
    rw [sub_mul,map_sub,hh _ hc,sub_self])
  rwa [map_sub,Y.fix _ hb,sub_eq_zero] at he

def cov {ι κ : Type} (u : ι → R) (v : κ → R) : Matrix ι κ R :=
  (vecMulVec u v).map Y.e

theorem cov_entry {ι κ : Type} (u : ι → R) (v : κ → R) (i : ι) (j : κ) :
    Y.cov u v i j = Y.e (u i * v j) := rfl
end Base

end Katznelson.Lifting.Averaging.ZeroMean
end
