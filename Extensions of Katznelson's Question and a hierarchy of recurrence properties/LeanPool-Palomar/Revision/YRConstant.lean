module
public import Revision.YRAvoid
public import Revision.YRPeriodic

/-! A positive event is not orthogonal to the periodic subspace, since its pairing with one is its mass. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.RationalPart
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Joining ZeroMean.Realized
variable {Z : Process} {J : Law Z}

theorem pos_per {A : Set Z.Y} (ha : Z.Pos A) : (mark ha).vec ∉ (per Z)ᗮ := by
  let e := Signal.const Z 1
  have hp : e.vec ∈ per Z := by
    apply in_per (d:=1) one_ne_zero
    apply Lp.ext
    refine (power_ae _ _).trans (EventuallyEq.trans ?_ e.ae.symm)
    exact (Z.mp 1).quasiMeasurePreserving.ae e.ae
  intro h
  have hh := (Submodule.mem_orthogonal _ _).mp h _ hp
  have hev : ⟪e.vec,(mark ha).vec⟫ = Z.μ.real A := by
    change Signal.value Z (mark ha).vec = _
    rw [Signal.read]
    have he (z : Z.Y) : ((mark ha) z).re = A.indicator (fun _ => (1:ℝ)) z := by
      by_cases hz : z ∈ A <;> simp [mark,hz]
    simp_rw [he]
    rw [integral_indicator ha.1,setIntegral_const,smul_eq_mul,mul_one]
  exact (ENNReal.toReal_pos ha.2.ne' (measure_ne_top _ _)).ne' (hev.symm.trans hh)


end Katznelson.Lifting.Averaging.RationalPart
end
