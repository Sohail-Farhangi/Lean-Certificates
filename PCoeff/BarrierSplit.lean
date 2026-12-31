module

public import PCoeff.BarrierBottom

/-! # Splitting the area according to the section side -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Barrier
open Prism.Shape
variable {l h : Fin k}

open Stamp Stamp.Pane
variable {I J : Set (ℝ × ℝ)}


def cap (p : Rows (Fin k)) (x z : Fin k → ℝ) (j : Fin k) :=
  piece p.top x j ×ˢ Ico 0 (L p z j)

def foot (p : Rows (Fin k)) (x z : Fin k → ℝ) (j : Fin k) :=
  piece p.bottom x j ×ˢ Ico (R p z j) 0

theorem split_read (Z : Floor W p x z d P) (hm : Measurable (Function.uncurry P))
    (hA : MeasurableSet A) (j : Fin k) :
    Stamp.Pane.read (Function.uncurry P ⁻¹' A) p x z j =
      volume.real (cap p x z j ∩ (Function.uncurry P ⁻¹' A)) +
      volume.real (foot p x z j ∩ (Function.uncurry P ⁻¹' A)) := by
  have hr := Z.below j
  have hh : roof p z j = L p z j + -R p z j := by rw [roof,sub_eq_add_neg]
  have he : extent (Function.uncurry P ⁻¹' A) (L p x j) (L p z j) (x j) (-R p z j) =
      extent (Function.uncurry P ⁻¹' A) (R p x j) (R p z j) (x j) (-R p z j) := by
    apply Stamp.Pane.equal
    intro u hu y _
    change P _ _ ∈ A ↔ P _ _ ∈ A
    rw [show L p z j+y = roof p z j+(R p z j+y) by rw [hh]; ring,Z.over _ _ hu]
  rw [Stamp.Pane.read,hh,upward (hA.preimage hm) (Z.above _) (neg_nonneg.mpr hr),zero_add,he]
  simp only [extent,block,zero_add,add_neg_cancel,cap,foot,piece,L,R]

end Barrier

end Riding

end Defect

end PMix.Fixed
