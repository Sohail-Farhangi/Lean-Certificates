module

public import PCoeff.MeterPane
public import PCoeff.MeterEscape

/-! # Both signs of the horizontal endpoint correction -/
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


theorem oneWay (Z : Floor W p x z d P) (hd : 0 < d)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hy : y ∈ Ico 0 (height p z i)) (hb : b ∈ Ico 0 (height p z j))
    (he : W.H.move s (P (L p x i+u) y) = P (L p x j+v) b)
    (hs : s ∈ Icc 0 (x l)) :
    Mute x l (u+s-v) ∨ Mute x l (u+s-v-x l) := by
  by_cases hi : i = l
  · subst i
    rcases lt_or_ge (u+s) (x l) with h|h
    · have hw : u+s ∈ Ico 0 (x l) := ⟨add_nonneg hu.1 hs.1,h⟩
      have he' := hy
      rw [height_roof] at he'
      rw [Z.along l _ _ _ hu hw he'] at he
      rw [sub_eq_zero.mpr (coords Z hw hv hy hb he).2.1]
      exact .inl Mute.zero
    exact .inr (escape Z hd hu hv hy hb he h hs)
  exact .inl (Keel.horizontal_pos Z hd hu hv hy hb he hi hs)

theorem signedCorrection (Z : Floor W p x z d P) (hd : 0 < d)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hy : y ∈ Ico 0 (height p z i)) (hb : b ∈ Ico 0 (height p z j))
    (he : W.H.move s (P (L p x i+u) y) = P (L p x j+v) b)
    (hs : |s| ≤ x l) :
    (Mute x l (u+s-v) ∨ Mute x l (v+(-s)-u-x l)) ∨ Mute x l (u+s-v-x l) := by
  rcases le_total 0 s with h|h
  · exact (oneWay Z hd hu hv hy hb he ⟨h,(abs_le.mp hs).2⟩).imp_left Or.inl
  have he' : W.H.move (-s) (P (L p x j+v) b) = P (L p x i+u) y := by
    rw [← he,← W.H.add,add_neg_cancel,W.H.zero]
  rcases oneWay Z hd hv hu hb hy he' (l:=l)
      ⟨neg_nonneg.mpr h,neg_le.mp (abs_le.mp hs).1⟩ with h₀|h₀
  · exact .inl (.inl (by rw [show u+s-v = -(v+(-s)-u) by ring]; exact h₀.neg))
  exact .inl (.inr h₀)

end Meter
end Riding
end Defect
end PMix.Fixed
