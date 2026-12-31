module

public import PCoeff.AltoAcross
public import PCoeff.AltoCost
public import PCoeff.AltoMany

/-! # Reaching the inverse jump scale -/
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


theorem reach [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (Z : Floor W p x z d P) (hd : 0 < d) (hc : Calibrated Z hm K) (hk : 0 < K)
    (hx : Independent x) (hf : Grid f) (hs : x ⬝ᵥ f = s) (hl : 5*|s| ≤ x l)
    (hg : 4*|p.jump x l| ≤ x l) (ht : 0 < t)
    (hb : 10*K*error W s t < x l*height p z l)
    (hL : |s| * height p z l < t*|p.jump x l|) (hS : error W s t ≤ 1/20) :
    K ≤ 8*(t*|p.jump x l|) := by
  have hg' := pos_of_mul_pos_right ((mul_nonneg (abs_nonneg _) (Z.high _).le).trans_lt hL) ht.le
  have h₀ : 0 ≤ error W s t := measureReal_nonneg
  have h₁ := active Z hc hk.le hx (by linarith only [hg,hg']) ht.le
    (by linarith only [hl,abs_nonneg s])
    (by linarith only [hb,mul_nonneg hk.le h₀]) hL hf hs
  obtain ⟨r,hr,he,hr'⟩ := scale hf hs h₁ 5
  have hm₀ := repeat_cost W s t 5
  norm_num at he hr' hm₀
  have he' : |5*s| ≤ x l := by rwa [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 5)]
  have ha := across (t:=5*t) Z hd hc hk hx hr he he' hg (by linarith only [hm₀,hS]) hr'
    (by positivity) hg'
  linarith only [ha]

end Alto
end Riding
end Defect
end PMix.Fixed
