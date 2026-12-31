module

public import PCoeff.ChimePreserve
public import PCoeff.ChimeBill

/-! # An affordable overlap test independent of the return count -/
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


namespace Chime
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

open Gust Meter
variable {s₂ t₂ t₁ : ℝ} {j₁ : ℤ}


theorem incompatible (Z : Floor W p x z d P) (hA : Calibrated Z hm K) (hK : 0 ≤ K)
    (hx : Independent x) (hp : Keel.Facing β (L p x i) (R p x i))
    (hg : 4*|p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|)
    (hd : 4*|s| ≤ x i) (hf : Grid f) (hs : x ⬝ᵥ f = s)
    (a c t : ℝ) (hF : ∀ u ∈ F, u ∈ lane p x i ∧ u+a ∈ lane p x i ∧
      ∃ r w₁ w₂ t₁, Run W P p x i β u (u+a) r c ∧ w₁ ∈ lane p x i ∧
        w₂ ∈ lane p x i ∧ congruent (p.jump x i) (w₁-u) s ∧
        Run W P p x i β w₁ w₂ t₁ c ∧ ¬ congruent (p.jump x i) (w₂-w₁) a) :
    x i*height p z i*volume.real F ≤ 16*K*error W s t*|p.jump x i| := by
  refine bill Z hA hK hg hg' hd a t fun u hu ↦ ?_
  obtain ⟨h₁,h₂,_,_,_,_,h,h₃,h₄,⟨j,hj⟩,h',h₅⟩ := hF u hu
  by_contra! h₆
  apply h₅
  simpa only [add_sub_cancel_left] using preserve Z hx hp hg hg' hd hf hs h₁ h₆.1 h₂ h₆.2 h
    h₃ h₄ (j₁:=j) (by linarith only [hj]) h'

end Chime
end Riding
end Defect
end PMix.Fixed
