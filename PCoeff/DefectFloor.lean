module

public import PCoeff.EdgeSeparate
public import PCoeff.DefectSeam
public import PMix.ZipChart

/-! # Flat coordinates on a coherent suspension -/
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


structure Floor (W : Axes μ) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (d : ℝ) (P : ℝ → ℝ → X) : Prop extends PMix.Zip.Chart W.H P d p x z where
  valid : p.Valid
  widths : ∀ i, 0 < x i
  up : ∀ a s t, W.V.move s (P a t) = P a (t+s)
  inject : ∀ i j a b t, a ∈ piece p.top x i → b ∈ piece p.top x j →
    t ∈ Ico 0 (height p z i) → P a t = P b 0 → a = b ∧ t = 0


variable (Z : Floor W p x z d P)

omit [MeasurableEq X] [IsFiniteMeasure μ]

theorem height_roof (p : Rows (Fin k)) (z : Fin k → ℝ) (i : Fin k) :
    height p z i = roof p z i := by
  rw [height_eq,Suspend.up,dn,roof,sub_eq_add_neg]

include Z
theorem Floor.high (i : Fin k) : 0 < height p z i := by
  rw [height_roof]
  exact Z.pos i

theorem Floor.first_return (ha : a ∈ piece p.top x i) (t : ℝ) :
    P a (height p z i + t) = P (p.iet x a) t := by
  have h : a - L p x i ∈ Ico 0 (x i) := by
    rw [piece,mem_Ico] at ha
    unfold L
    exact ⟨sub_nonneg.mpr ha.1,by linarith only [ha.2]⟩
  rw [height_roof,show a = L p x i + (a - L p x i) by ring] -- isolate the relative coordinate
  rw [Z.over i _ h t,Z.valid.iet_offset Z.widths i h]

end Defect

end PMix.Fixed
