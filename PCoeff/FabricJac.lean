module

public import PCoeff.FabricLaw
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The planar Jacobian for independently scaled coordinates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

variable {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {c h : ℝ}
  {l : List (Arrow (Fin k))} {q : Rows (Fin k)} {w : Fin k → ℝ}

open scoped Matrix
variable {B T U : Sheet k}


def stretch2 (c h : ℝ) := Prod.map (c * ·) (h * ·)
def jac (c h : ℝ) := ENNReal.ofReal |c⁻¹| * ENNReal.ofReal |h⁻¹|

theorem project_area (hc : 0 < c) (hh : 0 < h) :
    Measure.map (stretch2 c h) volume = jac c h • volume := by
  have m (a : ℝ) : Measurable (a * ·) := measurable_const.mul measurable_id
  rw [stretch2,Measure.volume_eq_prod,← Measure.map_prod_map _ _ (m c) (m h),
    Real.map_volume_mul_left hc.ne',Real.map_volume_mul_left hh.ne',
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,jac]

theorem project_embed (hc : 0 < c) (hh : 0 < h) :
    MeasurableEmbedding (stretch2 c h) := by
  have m (a : ℝ) : Measurable (a * ·) := measurable_const.mul measurable_id
  refine ((m c).prodMap (m h)).measurableEmbedding ?_
  intro x y he
  exact Prod.ext (mul_left_cancel₀ hc.ne' (congrArg Prod.fst he))
    (mul_left_cancel₀ hh.ne' (congrArg Prod.snd he))

end Fabric

end PMix.Fixed
