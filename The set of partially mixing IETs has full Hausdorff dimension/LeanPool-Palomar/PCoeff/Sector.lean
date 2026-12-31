module

public import PCoeff.RauzyVolume

/-! # Projective charts cut by a linear functional -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Radial MeasureTheory.Measure Module
open scoped Pointwise
variable {k : ℕ} (L : Space k →ₗ[ℝ] ℝ) {S U : Set (Space k)} {R B : ℝ}


def dir (x : Space k) : Space k := (L x)⁻¹ • x

def cut (S : Set (Space k)) (R : ℝ) : Set (Space k) :=
  {x | dir L x ∈ S ∧ L x ∈ Set.Ioc 0 R}

def rays (S : Set (Space k)) :=
  (volume.restrict (cut L S 1)).map (dir L)

theorem dir_meas : Measurable (dir L) :=
  L.continuous_of_finiteDimensional.measurable.inv.smul measurable_id

theorem cut_meas (hs : MeasurableSet S) (R : ℝ) : MeasurableSet (cut L S R) :=
  (hs.preimage (dir_meas L)).inter
    (measurableSet_Ioc.preimage L.continuous_of_finiteDimensional.measurable)

theorem dir_scale (h : R ≠ 0) (x : Space k) : dir L (R • x) = dir L x := by
  rw [dir,map_smul,smul_eq_mul,mul_inv,smul_smul,mul_right_comm,
    inv_mul_cancel₀ h,one_mul,dir]

theorem dir_restore {x : Space k} (h : L x ≠ 0) : L x • dir L x = x :=
  smul_inv_smul₀ h _

theorem rays_apply (S : Set (Space k)) (hu : MeasurableSet U) :
    rays L S U = volume (cut L (U ∩ S) 1) := by
  rw [rays,Measure.map_apply (dir_meas L) hu,Measure.restrict_apply (hu.preimage (dir_meas L))]
  congr 1
  ext x
  exact and_assoc.symm

theorem rays_univ (S : Set (Space k)) : rays L S Set.univ = volume (cut L S 1) := by
  rw [rays_apply L S MeasurableSet.univ,Set.univ_inter]

end Sector
end PMix.Fixed
