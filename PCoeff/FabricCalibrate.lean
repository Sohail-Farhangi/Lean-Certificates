module

public import PCoeff.FabricLaw
public import PCoeff.DefectCell
public import PCoeff.DefectPulse
public import PCoeff.DefectFaults

/-! # The exact cell calibration of the suspension -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)


theorem law_area (E : Set B.Points) : B.mass * B.law.real E = B.area.real E := by
  rw [measureReal_def,law,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal B.mass_pos.le,mul_inv_cancel_left₀ B.mass_pos.ne']
  rfl

theorem calibrated : Defect.Calibrated B.floor B.mput B.mass := by
  intro E he
  rw [B.law_area E,measureReal_def,B.area_sum E he,
    ENNReal.toReal_sum (fun i _ ↦ B.patch_finite E i)]
  apply Finset.sum_congr rfl
  intro i _
  change _ = volume.real ((Ico 0 (B.w i) ×ˢ Ico 0 (height B.row B.z i)) ∩ {q : ℝ × ℝ | B.put (B.L i+q.1) q.2 ∈ E})
  rw [Defect.height_roof]
  rfl

theorem covered : Defect.Room.Full B.row B.w B.z B.put := B.full

theorem horiz : Defect.horizontal B.axes := B.joint_h

theorem unit : B.law.real Set.univ = 1 := by simp [measureReal_def]

end Sheet

end Fabric

end PMix.Fixed
