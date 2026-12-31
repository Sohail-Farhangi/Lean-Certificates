module

public import PCoeff.CoveHigh

/-! # Separation from the first minimum, on either side -/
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


theorem Apart.before (hz : Apart z τ) (hlen : (U++j::V).length ≤ 2*k)
    (hh : High z A c (U++j::V)) (hc : c = A + spanLen (U++[j]) z) :
    High z A (c+τ) U := by
  intro E F hn he
  subst U
  have hg := hh E (F++j::V) hn (List.append_assoc ..)
  rw [List.append_assoc,spanLen_append] at hc
  have ha := hz (F++[j]) (by simp) (by simp at hlen ⊢; omega)
  rw [abs_of_nonpos (by linarith : spanLen (F++[j]) z ≤ 0)] at ha
  linarith

theorem Apart.after (hz : Apart z τ) (hlen : (U++j::V).length ≤ 2*k)
    (hh : High z A c (U++j::V)) (hc : c = A + spanLen (U++[j]) z) :
    High z c (c+τ) V := by
  intro E F hn he
  subst V
  have hg := hh ((U++[j])++E) F (by simp) (by simp)
  rw [spanLen_append] at hg
  have ha := hz E hn (by simp at hlen; omega)
  rw [abs_of_nonneg (by linarith : 0 ≤ spanLen E z)] at ha
  linarith

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
