module

public import PCoeff.CoveLowest
public import PCoeff.CoveBefore

/-! # The minimum is either at the barrier or isolated on both sides -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Cove
variable {τ ρ : ℝ} {W D₁ D₂ : List (Fin k)} {d₀ : Fin k → Fin k → Prop}


def Clear (z : Fin k → ℝ) (τ A b : ℝ) (W : List (Fin k)) :=
  ∀ U V, U ≠ [] → W = U++V →
    τ ≤ A + spanLen U z ∧ (b ≤ A + spanLen U z ∨ A + spanLen U z + τ ≤ b)

theorem Clear.alternative (hz : Apart z τ) (hh : Clear z τ A b W)
    (hn : W ≠ []) (hlen : W.length ≤ 2*k) :
    High z A b W ∨ ∃ U j V c, W = U++j::V ∧ c = A + spanLen (U++[j]) z ∧
      τ ≤ c ∧ c+τ ≤ b ∧ High z A (c+τ) U ∧ High z c (c+τ) V := by
  obtain ⟨U,j,V,rfl,hm⟩ := lowest hn z A
  obtain ⟨h₀,h|h⟩ := hh (U++[j]) V (by simp) (by simp)
  · exact Or.inl (hm.weaken h)
  exact Or.inr ⟨U,j,V,_,rfl,rfl,h₀,h,hz.before hlen hm rfl,hz.after hlen hm rfl⟩

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
