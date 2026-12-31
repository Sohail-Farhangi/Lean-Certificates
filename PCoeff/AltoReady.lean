module

public import PCoeff.AltoForced

/-! # Sampling a column with a known nonzero entry -/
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


namespace Alto
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}


structure Ready (p : Rows (Fin k)) (x z f : Fin k → ℝ) (s u K : ℝ) (l : Fin k) : Prop where
  integral : Grid (height p f)
  present : height p f l ≠ 0
  independent : Independent x
  gap : 4*|p.jump x l| ≤ x l
  pos : 0 < |p.jump x l|
  width : 5*|s| ≤ x l
  mass : 10*K*u ≤ x l*height p z l

theorem Ready.use [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (Z : Floor W p x z d P) (hd : 0 < d) (hc : Calibrated Z hm K) (hk : 0 < K)
    (hr : Ready p x z f s u K l) (hs : x ⬝ᵥ height p f = s) (ht : 0 < t)
    (hE : error W s t ≤ u) (hu : u ≤ 1/20) :
    K ≤ 8*(t*|p.jump x l|) ∧
    Plentiful W (inside P p x z l (Ico 0 (x l))) (5*s) (5*t) (x l*height p z l) K := by
  obtain ⟨r,hg,he,hr'⟩ := scale hr.integral hs hr.present 5
  have hm₀ := repeat_cost W s t 5
  norm_num at he hr' hm₀
  have he' : |5*s| ≤ x l := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 5)]; exact hr.width
  have hh : error W (5*s) (5*t) ≤ 5*u := by linarith only [hE,hm₀]
  have ha := across (t:=5*t) Z hd hc hk hr.independent hg he he' hr.gap
    (by linarith only [hh,hu]) hr' (by positivity) hr.pos
  refine ⟨by linarith only [ha],many Z hd hc hk hr.independent hg he he' hr.gap
    (by positivity) ?_ hr' (by positivity) hr.pos⟩
  linarith only [hr.mass,mul_le_mul_of_nonneg_left hh hk.le]

end Alto
end Riding
end Defect
end PMix.Fixed
