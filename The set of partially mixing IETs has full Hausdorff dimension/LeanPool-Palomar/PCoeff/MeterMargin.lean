module

public import PCoeff.PathHorizontal
public import PCoeff.PathEndpoints

/-! # Reading the common entry count up to an endpoint correction -/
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


namespace Meter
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


theorem margin (hx : Independent x) (hf : Grid f) (hs : x ⬝ᵥ f = s)
    (hc : Count x l β i j (v-u) c)
    (hm : Mute x l (u+s-v) ∨ Mute x l (v+(-s)-u-x l)) :
    |c - Keel.sign β*f l| ≤ 2 := by
  obtain ⟨g,hg,he,hh⟩ := hc
  have h : f l - g l = 0 ∨ g l - f l = 1 := by
    rcases hm with hm | hm
    · left
      simpa only [Pi.sub_apply] using
        hm.entry hx (hf.sub hg) (by rw [dotProduct_sub,he,hs]; ring)
    have h₀ := hm.entry hx ((hg.sub hf).sub (vector_grid [l])) (by
      rw [dotProduct_sub,dotProduct_sub,vector_one,dotProduct_single,mul_one,hs,he]
      ring)
    simp only [Pi.sub_apply,vector_one,Pi.single_eq_same] at h₀
    exact Or.inr (sub_eq_zero.mp h₀)
  rw [abs_le]
  cases β <;> simp only [Keel.sign,PathCost.flag,ite_true,Bool.false_eq_true,ite_false,
    false_and,true_and] at hh ⊢ <;> grind

end Meter
end Riding
end Defect
end PMix.Fixed
