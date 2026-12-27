module
public import Revision.ZRotate

/-! Conditional kernels: range, positivity, and exact Parseval frames. -/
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

def block (u : ι → R) : Submodule ℝ R where
  carrier := {x | ∃ a : ι → R, (∀ i, a i ∈ Y.S) ∧ x = a ⬝ᵥ u}
  zero_mem' := ⟨0,fun _ => Y.S.zero_mem,by rw [zero_dotProduct]⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,fun i => Y.S.add_mem (ha i) (hb i),(add_dotProduct ..).symm⟩
  smul_mem' := by
    rintro c _ ⟨a,ha,rfl⟩
    exact ⟨c • a,fun i => Y.S.toSubmodule.smul_mem c (ha i),(smul_dotProduct ..).symm⟩

theorem in_block (u : ι → R) (i : ι) : u i ∈ Y.block u := by
  classical
  refine ⟨Pi.single i 1,fun j => ?_,by simp⟩
  by_cases h : j = i <;> simp [h]

theorem in_K (u v : ι → R) (x : R) : Y.K u v x ∈ Y.block u :=
  ⟨fun i => Y.e (v i*x),fun _ => Y.mem _,dotProduct_comm u _⟩

def Frame (u : ι → R) := ∀ i, Y.K u u (u i) = u i

theorem test_block (u : ι → R) {L : R →ₗ[ℝ] R} (h : Local Y H L)
    (he : ∀ i, L (u i) = u i) {x : R} (hx : x ∈ Y.block u) : L x = x := by
  obtain ⟨a,ha,rfl⟩ := hx
  simp only [dotProduct,map_sum,h.1 _ (ha _),he]

theorem K_zero (u : ι → R) {x : R} (hx : x ∈ Y.block u) (hz : Y.K u u x = 0) : x = 0 := by
  have he := (Y.null_iff u x).mp (by rw [hz,zero_mul,map_zero])
  apply φ.separate
  have hv (y : R) (hy : y ∈ Y.block u) : Y.e (y*x) = 0 := by
    obtain ⟨a,ha,rfl⟩ := hy
    rw [dotProduct,Finset.sum_mul,map_sum]
    exact sum_eq_zero fun i _ => by rw [mul_assoc,Y.pull _ (ha i),he,mul_zero]
  rw [← Y.total,hv _ hx,map_zero]

end Base

end Katznelson.Lifting.Averaging.ZeroMean
end
