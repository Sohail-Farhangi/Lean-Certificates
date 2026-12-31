module

public import PCoeff.PaneTop
public import PCoeff.PaneBottom

/-! # Transport of the integral identity through all cuts -/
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

namespace Stamp

open Prism.Hinge.Strand Prism.Hinge.Thread
variable {l : List (Arrow (Fin k))} {p₁ : Rows (Fin k)}

namespace Pane
variable {I J : Set (ℝ × ℝ)} {r₁ t₁ r₂ t₂ : ℝ}


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem travel (h : Walk p l r₀) (hp : p.Valid) (hw : Widths l x a₀)
    (hd : ∀ j, d ≤ a₀ j)
    (Z : PMix.Zip.Chart W.H P d p x (product ℝ l *ᵥ z))
    (hm : Measurable (Function.uncurry P)) (hA : MeasurableSet A) :
    ∑ m, read (Function.uncurry P ⁻¹' A) p x (product ℝ l *ᵥ z) m =
    ∑ m, read (Function.uncurry P ⁻¹' A) r₀ a₀ z m := by
  induction h generalizing x with
  | nil =>
    simp only [hw.2,show product ℝ ([] : List (Arrow (Fin k))) = 1 from rfl,Matrix.one_mulVec]
  | @cons p q r f l he h ih =>
    obtain ⟨y,hy,hw⟩ := hw
    rw [show product ℝ (f::l) = f.matrix ℝ * product ℝ l by rfl,← Matrix.mulVec_mulVec] at Z ⊢
    have hv := (hd f.winner).trans (Edge.width_mono hw _)
    refine Eq.trans ?_ (ih (he.valid hp) hw (Z.step he hp hy (subt he _) hv))
    have h₁ := table (he.cuts hp hy) hy.2.2
    have h₂ := table (signed he hp (product ℝ l *ᵥ z)) (subt he _)
    have hx := (he.width_iff.mp hy).1
    cases ha : f.side
    · rw [ha,Rows.winning,Rows.losing,Rows.winning,Rows.losing] at h₁ h₂
      exact top Z hm ⟨h₁,h₂,he.1,hy.1 _,hx _,hv⟩ hA
    rw [ha,Rows.winning,Rows.losing,Rows.winning,Rows.losing] at h₁ h₂
    exact bottom Z hm ⟨h₁,h₂,he.1,hy.1 _,hx _,hv⟩ hA

end Pane

end Stamp

end Defect

end PMix.Fixed
