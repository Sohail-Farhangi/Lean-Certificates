module

public import PCoeff.CoveRails

/-! # Clearance at a barrier given by one or both terminal heights -/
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


theorem Apart.finish (hz : Apart z τ) (hlen : W.length ≤ 2*k)
    (hu : W = U++V) (ht : A+spanLen U z < A+spanLen W z) :
    A+spanLen U z + τ ≤ A+spanLen W z := by
  subst W
  rw [spanLen_append] at ht ⊢
  have hp : 0 < spanLen V z := by linarith
  have ha := hz V (by rintro rfl; simp [spanLen] at hp) (by simp at hlen; omega)
  rw [abs_of_pos hp] at ha
  linarith

theorem Apart.both (hz : Apart z τ) (hlen : W.length+B.length ≤ 2*k)
    (hh : High z 0 0 W) :
    Clear z τ 0 (min (spanLen W z) (-spanLen B z)) W := by
  intro U V hn he
  have hu := hh U V hn he
  rw [zero_add] at hu ⊢
  refine ⟨?_,?_⟩
  · have ha := hz U hn (by rw [he,List.length_append] at hlen; omega)
    rw [abs_of_nonneg hu] at ha
    exact ha.le
  rcases le_or_gt (min (spanLen W z) (-spanLen B z)) (spanLen U z) with h|h
  · exact .inl h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  have ha := hz (U++B) (by simp [hn]) (by rw [he,List.length_append] at hlen; simp; omega)
  rw [spanLen_append,abs_of_neg (by linarith : spanLen U z + spanLen B z < 0)] at ha
  have hf := hz.finish (by omega : W.length ≤ 2*k) he (A:=0) (by simpa using h₁)
  exact .inr (le_min (by linarith) (by linarith))

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
