module

public import PCoeff.GridCount
public import PCoeff.MaxPack
public import PCoeff.Section

/-! # The cost of the inverse-square cover -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]


variable {p : ℝ}

theorem ball_diam (x : Space d) (b : ℝ) :
    ediam (closedBall x (2*b)) ≤ ENNReal.ofReal (4*b) := by
  refine ediam_le_of_forall_dist_le fun y hy z hz ↦ ?_
  refine (dist_triangle y x z).trans ?_
  linarith only [mem_closedBall.mp hy,mem_closedBall.mp hz,dist_comm x z]

theorem canon (hd : 1 ≤ d) (p : ℝ) :
    (d:ℝ) - 2 - 2 * Section.rhs (k:=d) p = -p := by
  unfold Section.rhs ambient
  rw [Nat.cast_sub hd,Nat.cast_one]
  ring

theorem formula (hd : 1 ≤ d) (p r K : ℝ) :
    K * exp (((d:ℝ)-2)*r) * (4*scale r)^(Section.rhs (k:=d) p) =
      K * 4^(Section.rhs (k:=d) p) * exp (-p*r) := by
  rw [scale,mul_rpow (by norm_num) (exp_pos _).le,← Real.exp_mul,
    mul_assoc,mul_left_comm (exp _),← Real.exp_add,← mul_assoc]
  have he := congrArg (fun t : ℝ ↦ t*r) (canon hd p)
  rw [show ((d:ℝ)-2)*r + -2*r*Section.rhs (k:=d) p = -p*r by linarith]

end Upper

end Radial

end PMix.Fixed
