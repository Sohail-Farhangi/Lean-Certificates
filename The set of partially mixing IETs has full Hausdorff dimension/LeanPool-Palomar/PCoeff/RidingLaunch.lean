module

public import PCoeff.PaneCalibrate
public import PCoeff.StampLocated

/-! # The point at the far edge is determined by its short horizontal germ -/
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


def AtEdge (H : Motion X) (P : ℝ → ℝ → X)
    (p : Rows (Fin k)) (x : Fin k → ℝ) (i : Fin k) (y : ℝ) (q : X) :=
  H.move (x i) (P (L p x i) y) = q

omit [MeasurableSpace X] [MeasurableEq X]

theorem launch (Z : PMix.Zip.Chart H P d p x z)
    (hx : ∀ i, 0 < x i) (hy : y ∈ Ico 0 (roof p z i))
    (ha : a ∈ Ioc 0 (x i))
    (he : H.move (-a) q = P (L p x i + (x i-a)) y) :
    AtEdge H P p x i y q := by
  apply (H.move (-a)).injective
  rw [he,← H.add]
  have hu : (0 : ℝ) ∈ Ico 0 (x i) := ⟨le_rfl,hx i⟩
  have hu' : (0 : ℝ) + (x i + -a) ∈ Ico 0 (x i) :=
    ⟨by linarith only [ha.2],by linarith only [ha.1]⟩
  simpa only [zero_add,add_zero,sub_eq_add_neg] using Z.along i _ _ _ hu hu' hy

theorem AtEdge.follow (h : AtEdge H P p x i y q)
    (Z : PMix.Zip.Chart H P d p x z) (hu : u ∈ Ico 0 (x i))
    (hy : y ∈ Ico 0 (roof p z i)) :
    H.move s (P (L p x i+u) y) = H.move (u+s-x i) q := by
  have hn := Z.along i 0 u _ ⟨le_rfl,hu.1.trans_lt hu.2⟩ (by simpa using hu) hy
  rw [add_zero,zero_add] at hn
  unfold AtEdge at h
  rw [← hn,← H.add,← h,← H.add,show x i + (u+s-x i) = u+s by ring]

end Riding

end Defect

end PMix.Fixed
