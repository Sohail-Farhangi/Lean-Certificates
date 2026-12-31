module

public import PCoeff.BarrierFoot

/-! # Moving the upper strip to its landing coordinate -/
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


def arrivalBox (p : Rows (Fin k)) (x z : Fin k → ℝ) (i : Fin k) (I : Set (ℝ × ℝ)) :=
  (piece p.bottom x i ×ˢ Ico 0 (L p z i)) ∩
    ((fun q : ℝ × ℝ ↦ (q.1 - p.jump x i,q.2)) ⁻¹' I)

theorem arrival_area (I : Set (ℝ × ℝ)) (p : Rows (Fin k)) (x z : Fin k → ℝ) (i : Fin k) :
    volume.real (cap p x z i ∩ I) = volume.real (arrivalBox p x z i I) := by
  have he : extent I (L p x i) 0 (x i) (L p z i) =
      extent ((fun q : ℝ × ℝ ↦ (q.1 - p.jump x i,q.2)) ⁻¹' I)
        (R p x i) 0 (x i) (L p z i) := by
    apply Stamp.Pane.equal
    intro u _ y _
    rw [mem_preimage]
    change _ ↔ (R p x i+u-p.jump x i,0+y) ∈ I
    rw [show R p x i+u-p.jump x i = L p x i+u by
      unfold Rows.jump L R
      ring]
  simp only [extent,block,zero_add] at he
  exact he

def portion (p : Rows (Fin k)) (x z : Fin k → ℝ) (i : Fin k) (I : Set (ℝ × ℝ)) (j : Fin k) :=
  arrivalBox p x z i I ∩ Prod.fst ⁻¹' piece p.top x j

theorem portion_meas (hI : MeasurableSet I) (i j : Fin k) :
    MeasurableSet (portion p x z i I j) := by
  have hm : Measurable (fun q : ℝ × ℝ ↦ (q.1 - p.jump x i,q.2)) :=
    (measurable_fst.sub_const _).prodMk measurable_snd
  exact ((measurableSet_Ico.prod measurableSet_Ico).inter (hI.preimage hm)).inter
    (measurableSet_Ico.preimage measurable_fst)

end Barrier

end Riding

end Defect

end PMix.Fixed
