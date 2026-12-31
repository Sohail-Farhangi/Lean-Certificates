module

public import PCoeff.GustPrice
public import PCoeff.GustRepeats

/-! # Normalized proportion of lanes lost in a broad column -/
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


theorem relative (Z : Floor W p x z d P) (hA : Calibrated Z hm K)
    (hg : 0 < |p.jump x i|) (hw : 4*|p.jump x i| ≤ x i)
    (hb : 4*(N*|s|) ≤ x i) (hK : 0 ≤ K) (t : ℝ) :
    x i * height p z i * volume.real (lanes W P p x i s t (x i/4) N) ≤
      8*K*N*error W s t * |p.jump x i| := by
  obtain ⟨m,h₁,h₂⟩ := repeats hg hw
  have he := price Z hA (i:=i) (N:=N) (s:=s) (M₁:=m) (a:=x i/4)
    (by linarith only [hb]) (by linarith only [hb,h₂]) hK t
  linarith only [mul_le_mul_of_nonneg_right he hg.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (Z.high i).le)
      (measureReal_nonneg (μ:=volume) (s:=lanes W P p x i s t (x i/4) N))]

end Gust
end Riding
end Defect
end PMix.Fixed
