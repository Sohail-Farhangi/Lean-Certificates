module

public import PCoeff.PathHorizontal
public import PCoeff.PathEndpoints

/-! # Controlling crossings of a broad column by the horizontal segment -/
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


def protectedStart (x : Fin k → ℝ) (l i : Fin k) (u s : ℝ) :=
  i = l → u+s ∈ Ico 0 (x l)

theorem transverse (Z : Floor W p x z d P) (hd : 0 < d)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hy : y ∈ Ico 0 (height p z i)) (hb : b ∈ Ico 0 (height p z j))
    (he : W.H.move s (P (L p x i+u) y) = P (L p x j+v) b)
    (hi : protectedStart x l i u s) (hs : |s| ≤ x l) :
    Mute x l (u+s-v) ∨ Mute x l (v+(-s)-u-x l) := by
  by_cases h : i = l
  · subst i
    have hh := hi rfl
    have h₁ : Here p z l (y-L p z l) := by rw [Here,add_sub_cancel,← height_roof]; exact hy
    have h₂ : Here p z j (b-L p z j) := by rw [Here,add_sub_cancel,← height_roof]; exact hb
    rw [height_roof] at hy
    rw [Z.along l _ _ _ hu hh hy] at he
    have h₃ := Riding.unique Z hh hv h₁ h₂ (by simpa only [cell,add_sub_cancel] using he)
    rw [sub_eq_zero.mpr h₃.2.1]
    exact .inl Mute.zero
  rcases le_total 0 s with h₀|h₀
  · exact .inl (Keel.horizontal_pos Z hd hu hv hy hb he h ⟨h₀,(abs_le.mp hs).2⟩)
  by_cases hj : j = l
  · subst j
    have he' : W.H.move (-s) (P (L p x l+v) b) = P (L p x i+u) y := by
      rw [← he,← W.H.add,add_neg_cancel,W.H.zero]
    exact .inr (PathCost.outgoing Z hd hv hu hb hy he' h
      ⟨neg_nonneg.mpr h₀,neg_le.mp (abs_le.mp hs).1⟩)
  exact .inl (Keel.horizontal Z hd hu hv hy hb he h hj hs)

end Meter
end Riding
end Defect
end PMix.Fixed
