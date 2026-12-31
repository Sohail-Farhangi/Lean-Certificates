module

public import PCoeff.FogControl
public import PCoeff.FogProduct

/-! # Scale-free estimate for bounded aspect ratios -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}


variable {R : ℝ}

def patch (p : Rows (Fin k)) (R d u : ℝ) :=
  Metric.closedBall (0 : Fin k → ℝ) (R*d) ×ˢ mist p (1/d) (u/d)

theorem patch_meas (p : Rows (Fin k)) (R d u : ℝ) : MeasurableSet (patch p R d u) :=
  measurableSet_closedBall.prod (mist_meas ..)

theorem patch_bound (hk : 3 ≤ k) (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (hz : ∀ m, 0 < height p z m) (hr : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d u : ℝ, 0 < d → u ∈ Ioc (0:ℝ) 1 →
      volume (patch p R d u) ≤ ENNReal.ofReal (K*u^(k-1)) := by
  obtain ⟨K,hK,h⟩ := mist_bound hk hp ho hz
  refine ⟨(2*R)^k*K,by positivity,?_⟩
  intro d u hd hu
  exact scale_product (by omega) hd hr (h _ _ (div_pos hu.1 hd)
    (div_le_div_of_nonneg_right hu.2 hd.le))

end Strand

end Hinge

end Prism
end PMix.Fixed
