module

public import PCoeff.PieceVolume
public import PCoeff.HingeSlab

/-! # Density cost of a width imbalance at a single subtraction -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


def narrow (i j : Fin k) (δ : ℝ) := {y : Fin k → ℝ | y i ≤ δ * y j}

def cover (x : Fin k → ℝ) (i : Fin k) (δ : ℝ) :=
  Set.pi Set.univ (fun j ↦ Ioc (0:ℝ) ((if j = i then δ else 1) / x j))

theorem cover_volume (hx : Tall x) (i : Fin k) (hd : 0 ≤ δ) :
    volume (cover x i δ) = ENNReal.ofReal (δ / ∏ j, x j) := by
  have hm (j : Fin k) : 0 ≤ (if j = i then δ else 1) / x j :=
    div_nonneg (by split <;> positivity) (hx.pos j).le
  rw [cover,volume_pi,Measure.pi_pi]
  simp only [Real.volume_Ioc,sub_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ hm j),Finset.prod_div_distrib,
    Finset.prod_ite_eq',ite_eq_left (Finset.mem_univ _)]

end Hazard
end Prism
end PMix.Fixed
