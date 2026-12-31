module

public import PCoeff.WakeTransport

/-! # Cost of two translated comparison chains over a finite sampling grid -/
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


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}




def sweep (W : Axes μ) (d t τ b : ℝ) (J F : ℕ) :=
  ⋃ j : Fin J, W.V.move (2*t-j.val*τ) ⁻¹' (Beam.lapse W d (j.val*τ) F ∪
    W.H.move b ⁻¹' Beam.lapse W d (j.val*τ) F)

omit [IsFiniteMeasure μ] in
theorem measurable_sweep (W : Axes μ) (d t τ b : ℝ) (J F : ℕ) :
    MeasurableSet (sweep W d t τ b J F) :=
  MeasurableSet.iUnion fun _ ↦ MeasurableSet.preimage
    ((Beam.measurable_lapse ..).union ((Beam.measurable_lapse ..).preimage
      (W.hor _).measurable)) (W.ver _).measurable

theorem cost (W : Axes μ) (s t τ b : ℝ) (J F : ℕ) :
    μ.real (sweep W |s| t τ b J F) ≤ J*(8*F*error W s t) := by
  unfold sweep
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine le_trans (b:=∑ _ : Fin J, 8*(F:ℝ)*error W s t) ?_ (by simp [nsmul_eq_mul])
  apply Finset.sum_le_sum
  intro j _
  have hm := Beam.measurable_lapse W |s| (j.val*τ) F
  rw [(W.ver _).measureReal_preimage (hm.union (hm.preimage (W.hor _).measurable)).nullMeasurableSet]
  refine (measureReal_union_le _ _).trans ?_
  rw [(W.hor _).measureReal_preimage hm.nullMeasurableSet]
  linarith only [Beam.rate W s (j.val*τ) t F]

end Wake
end Riding
end Defect
end PMix.Fixed
