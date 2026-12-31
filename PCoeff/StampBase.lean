module

public import PCoeff.ArcValue
public import PCoeff.ArcOne
public import PCoeff.FabricWalk

/-! # Recording the endpoint of every agreeing point in a suspension chart -/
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


def Seen (P : ℝ → ℝ → X) (A : Set X) (G : Set ℝ) (p : Rows (Fin k)) (x z : Fin k → ℝ) :=
  (∀ i u, u ∈ Ico 0 (x i) → ∀ y, y ∈ Ico 0 (L p z i) →
    P (L p x i + u) y ∈ A → L p x i + u ∈ G) ∧
  (∀ i u, u ∈ Ico 0 (x i) → ∀ y, y ∈ Ico (R p z i) 0 →
    P (R p x i + u) y ∈ A → R p x i + u ∈ G)

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem origin (h : Room m x z d g) (Z : Floor W p x z d P) (hs : |s| ≤ d)
    (he : Edge.Separated p (height p z)) (ht : 0 < t) (hw : cost (height p z) w = t) :
    Seen P (seek W s t) (Edge.good p x (vector w) s) p x z := by
  constructor
  · intro i u hu y hy hq
    obtain ⟨v,hv⟩ := h.read_low Z hs ht hu hy hq
    exact hv.good he hw
  intro i u hu y hy hq
  have hy' : roof p z i + y ∈ Ico (L p z i) (roof p z i) :=
    ⟨by rw [roof]; linarith only [hy.1],by linarith only [hy.2]⟩
  rw [← Z.over i u hu] at hq
  obtain ⟨v,hv⟩ := h.read_high Z hs ht hu hy' hq
  exact hv.good he hw

end Stamp

end Defect

end PMix.Fixed
