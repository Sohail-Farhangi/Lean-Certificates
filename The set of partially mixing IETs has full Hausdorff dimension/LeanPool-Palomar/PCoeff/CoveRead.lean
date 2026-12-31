module

public import PCoeff.CoveHigh

/-! # Reading a row's posted heights from ordered path sums -/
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


theorem span_negative (W : List (Fin k)) (z : Fin k → ℝ) : spanLen W (-z) = -spanLen W z := by
  induction W with
  | nil => simp [spanLen]
  | cons i W ih => simp [spanLen] at ih ⊢; linarith

theorem Apart.neg (hh : Apart z τ) : Apart (-z) τ :=
  fun W hn h ↦ by rw [span_negative,abs_neg]; exact hh W hn h

theorem High.upper (hh : High z (L p z i) b W) (h : Path (After p.top) i W l)
    (j) (hj : j ∈ W) : b ≤ post p z j := by
  obtain ⟨U,V,rfl,_⟩ := List.eq_append_cons_of_mem hj
  have he : L p z j = L p z i + spanLen U z := (cut h).1.distance z
  have ht := hh (U++[j]) V (by simp) (by simp)
  rw [spanLen_append,show spanLen [j] z = z j by simp [spanLen]] at ht
  rw [post,he,add_assoc]
  exact ht

theorem High.lower (hh : High (-z) (-(R p z i)) b W) (h : Path (After p.bottom) i W l)
    (j) (hj : j ∈ W) : b ≤ Under.post p z j := by
  obtain ⟨U,V,rfl,_⟩ := List.eq_append_cons_of_mem hj
  have he : R p z j = R p z i + spanLen U z := (cut h).1.distance z
  have ht := hh (U++[j]) V (by simp) (by simp)
  rw [span_negative,spanLen_append,show spanLen [j] z = z j by simp [spanLen]] at ht
  rw [Under.post,he]
  linarith

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
