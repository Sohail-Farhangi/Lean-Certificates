module

public import PCoeff.ChimeTransfer

/-! # Recovering a reduced shift everywhere in the central band -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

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


theorem adjusted (Z : Floor W p x z d P)
    (hg : 8*|p.jump x i| ≤ x i) (hd : 8*|s| ≤ x i)
    (ha : a ∈ Icc (x i/8) (x i/2)) (hu : u ∈ Ico a (a+|p.jump x i|))
    (hc : u ∉ lanes W P p x i s t a 1)
    (he : s₂ = s+j₁*p.jump x i) (he' : |s₂| ≤ |p.jump x i|) :
    Echo W P p x i s₂ (t+j₁*height p z i) u := by
  have h₀ : P (L p x i+u) 0 ∉ miss W s t := by
    intro h₀
    exact hc ⟨hu,Or.inl (mem_iUnion₂.mpr ⟨0,by simp,by simpa [W.H.zero] using h₀⟩)⟩
  have h₁ (e : ℝ) (h : 8*|e| ≤ x i) : u+e ∈ Ico 0 (x i) := by
    constructor <;> linarith only [ha.1,ha.2,hu.1,hu.2,hg,h,neg_le_abs e,le_abs_self e,abs_nonneg e]
  exact (echo Z (by simpa using h₁ 0 (by simp [le_of_lt (Z.widths i)]))
    (h₁ _ hd) h₀).adjust Z (h₁ _ hd) he (h₁ _ (by linarith only [he',hg]))

end Chime
end Riding
end Defect
end PMix.Fixed
