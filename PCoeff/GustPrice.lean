module

public import PCoeff.GustMany

/-! # The quantitative loss per full turn -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed









namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Gust
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}

open Windward
variable {n₂ : ℤ} {ε : ℝ}


theorem measurable_lanes (hm : Measurable (Function.uncurry P)) (W : Axes μ)
    (p : Rows (Fin k)) (x : Fin k → ℝ) (i : Fin k) (s t a : ℝ) (N : ℕ) :
    MeasurableSet (lanes W P p x i s t a N) := by
  apply measurableSet_Ico.inter
  exact (PathCost.measurable_faults ..).preimage
    (hm.comp ((measurable_const.add measurable_id').prodMk measurable_const))

theorem price (Z : Floor W p x z d P) (hA : Calibrated Z hm K)
    (ha : N*|s| ≤ a) (hb : a+M₁*|p.jump x i|+N*|s| ≤ x i) (hK : 0 ≤ K)
    (t : ℝ) :
    M₁ * volume.real (lanes W P p x i s t a N) * height p z i ≤
      K * (2*N*error W s t) := by
  have he := measureReal_mono (μ:=volume) (many Z ha hb t hm)
    (measure_ne_top_of_subset inter_subset_left (Defect.cell Z hm i).finite_pane)
  rw [Measure.volume_eq_prod,measureReal_prod_prod,copies_size (measurable_lanes hm ..)
    inter_subset_left (abs_nonneg _),show volume.real (Ico 0 (height p z i)) = height p z i by
      simp [measureReal_def,Real.volume_Ico,(Z.high i).le]] at he
  exact he.trans ((hA.dominated le_rfl i _ (PathCost.measurable_faults ..)).trans
    (mul_le_mul_of_nonneg_left (PathCost.faults_le ..) hK))

end Gust
end Riding
end Defect
end PMix.Fixed
