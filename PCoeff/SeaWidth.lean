module

public import PCoeff.SeaPrice
public import PCoeff.DefectExact

/-! # The horizontal and vertical margins of a passage -/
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


def breadth (x : Fin k → ℝ) (i j : Fin k) (U : List (Fin k)) (s : ℝ) :=
  min (x i) (spanLen U x + x j - s) - max 0 (spanLen U x - s)

def split (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k) (U : List (Fin k)) :=
  min (volume.real (openLine p z i j U)) (volume.real (closedLine p z i j U))

omit [IsFiniteMeasure μ]

theorem forward (Z : Floor W p x z d P) (hA : Calibrated Z hm A)
    (hd : 0 < d) (hz : 0 ≤ ∑ l, z l) (hx : Independent x) (hs : 0 ≤ s)
    (i j : Fin k) (U : List (Fin k)) (t : ℝ) :
    breadth x i j U s * split p z i j U ≤ A * error W s t := by
  let D := Ico (max 0 (spanLen U x - s)) (min (x i) (spanLen U x + x j - s))
  have he : ∀ u ∈ D, u ∈ Ico 0 (x i) ∧ ∃ v ∈ Ico 0 (x j), u+s = spanLen U x + v := by
    rintro u ⟨h₀,h₁⟩
    obtain ⟨ha,hb⟩ := max_le_iff.mp h₀
    obtain ⟨hc,hf⟩ := lt_min_iff.mp h₁
    exact ⟨⟨ha,hc⟩,u+s-spanLen U x,⟨by linarith,by linarith⟩,by ring⟩
  refine le_trans ?_ (price Z hA hd hz hx hs measurableSet_Ico he t)
  apply mul_le_mul_of_nonneg_right _ (le_min measureReal_nonneg measureReal_nonneg)
  rw [Real.volume_real_Ico]
  exact le_max_left _ _

end Sea
end Riding
end Defect
end PMix.Fixed
