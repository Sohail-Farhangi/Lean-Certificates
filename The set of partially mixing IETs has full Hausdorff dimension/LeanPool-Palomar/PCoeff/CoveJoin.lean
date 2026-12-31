module

public import PCoeff.CoveBoth

/-! # Concatenation and trimming at an intermediate vertex -/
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


theorem High.drop (hh : High z A b (U++V)) : High z (A+spanLen U z) b V := by
  intro D E hn he
  have ht := hh (U++D) E (by simp [hn]) (by simp [he])
  rwa [spanLen_append,← add_assoc] at ht

theorem High.tail (hh : High z A b (i::V)) : High z (A+z i) b V := by
  simpa [spanLen] using High.drop (U:=[i]) (V:=V) hh

theorem High.join (hh : High z A b U) (h : High z (A+spanLen U z) b V) :
    High z A b (U++V) := by
  induction U generalizing A with
  | nil => simpa [spanLen] using h
  | cons i U ih =>
    exact High.cons hh.head (ih hh.tail (by simpa [spanLen,add_assoc] using h))

theorem Apart.path (hz : Apart z τ) (hlen : D₁.length + W.length ≤ 2*k)
    (hh : High z (spanLen D₁ z) 0 W) :
    Clear z τ (spanLen D₁ z) (spanLen D₁ z + spanLen W z) W := by
  intro U V hn he
  have hu := hh U V hn he
  refine ⟨?_,?_⟩
  · have ha := hz (D₁++U) (by simp [hn]) (by rw [he,List.length_append] at hlen; simp; omega)
    rw [spanLen_append,abs_of_nonneg hu] at ha
    exact ha.le
  exact (le_or_gt _ _).imp_right (hz.finish (by omega) he)

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
