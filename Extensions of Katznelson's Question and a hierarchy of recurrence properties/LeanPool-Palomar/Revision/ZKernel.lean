module
public import Revision.ZLocal

/-! Conditional rank-one sums and the energy formula. -/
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

namespace Base
variable (Y : Base φ)

def K (u v : ι → R) : R →ₗ[ℝ] R where
  toFun f := ∑ i, u i * Y.e (v i*f)
  map_add' f g := by simp only [mul_add,map_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply,mul_smul_comm,map_smul,Finset.smul_sum]

theorem cost (u v : ι → R) (f g : R) :
    φ.m (Y.K u v f * g) = ∑ i, φ.m (Y.e (v i*f) * Y.e (u i*g)) := by
  simp only [K,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Y.total (u i * _ * _),mul_right_comm, Y.pull' _ (Y.mem _),mul_comm]

theorem swap (u v : ι → R) (f g : R) : φ.m (Y.K u v f * g) = φ.m (f * Y.K v u g) := by
  rw [Y.cost,mul_comm f,Y.cost]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem energy (u : ι → R) (f : R) : 0 ≤ φ.m (Y.K u u f * f) := by
  rw [Y.cost]; exact sum_nonneg fun _ _ => φ.nonneg _

theorem null_iff (u : ι → R) (f : R) :
    φ.m (Y.K u u f * f) = 0 ↔ ∀ i, Y.e (u i*f) = 0 := by
  rw [Y.cost]
  constructor
  · intro h i
    exact φ.separate ((sum_eq_zero_iff_of_nonneg (fun _ _ => φ.nonneg _)).mp h i (mem_univ _))
  intro h
  simp [h]

theorem kernel_base (u v : ι → R) (c : R) (hc : c ∈ Y.S) (x : R) :
    Y.K u v (c*x) = c * Y.K u v x := by
  simp only [K,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (v i),Y.pull _ hc,mul_left_comm c]
end Base

end Katznelson.Lifting.Averaging.ZeroMean
end
