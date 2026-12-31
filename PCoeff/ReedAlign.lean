module

public import PCoeff.ReedOther

/-! # Two central anchors, independently aligned -/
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


namespace Reed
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

open Chime Mosaic
variable {m₂ m₃ : ℤ}


theorem align (hg : 8*|p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|) (j : Fin k) :
    ∃ a b, a ∈ Icc (x i/8) (x i/2) ∧ a+b ∈ Icc (x i/8) (x i/2) ∧
      (∃ n : ℤ, a-L p x j = n*p.jump x i) ∧ (∃ m : ℤ, b = p.jump x j+m*p.jump x i) := by
  obtain ⟨a,ha,n,hn⟩ := Chime.wrap hg' (x i/4) 0 (L p x j)
  obtain ⟨v,hv,m,hm⟩ := Chime.wrap hg' (x i/4) (p.jump x j) a
  rw [zero_add] at hn
  exact ⟨a,v-a,⟨by linarith only [ha.1,hg,hg'],by linarith only [ha.2,hg,hg']⟩,
    ⟨by linarith only [hv.1,hg,hg'],by linarith only [hv.2,hg,hg']⟩,⟨n,hn⟩,m,hm⟩

theorem inside (hg : 8*|p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|)
    (ha : a ∈ Icc (x i/8) (x i/2)) (hb : a+b ∈ Icc (x i/8) (x i/2))
    (hu : u ∈ Ico a (a+|p.jump x i|)) :
    u ∈ Ico 0 (x i) ∧ u+b ∈ Ico 0 (x i) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hg,hg',ha.1,ha.2,hb.1,hb.2,hu.1,hu.2]

end Reed
end Riding
end Defect
end PMix.Fixed
