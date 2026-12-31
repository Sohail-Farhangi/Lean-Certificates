module

public import PCoeff.PathTransport

/-! # A single measurable exceptional set for all endpoint durations -/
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


namespace PathCost
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


def failed (W : Axes μ) (s t : ℝ) (N : ℕ) :=
  ⋃ j ∈ Finset.range N, W.H.move (j*s) ⁻¹' miss W s t

def faults (W : Axes μ) (s t : ℝ) (N : ℕ) :=
  failed W s t N ∪ failed W (-s) (-t) N



omit [IsFiniteMeasure μ] in
theorem measurable_failed (W : Axes μ) (s t : ℝ) (N : ℕ) :
    MeasurableSet (failed W s t N) :=
  (Finset.range N).measurableSet_biUnion fun _ _ ↦
    (Defect.measurable W _ _).preimage (W.hor _).measurable

omit [IsFiniteMeasure μ] in
theorem measurable_faults (W : Axes μ) (s t : ℝ) (N : ℕ) :
    MeasurableSet (faults W s t N) :=
  (measurable_failed ..).union (measurable_failed ..)



omit [IsFiniteMeasure μ] in
theorem failed_le (W : Axes μ) (s t : ℝ) (N : ℕ) :
    μ.real (failed W s t N) ≤ N*error W s t := by
  unfold failed
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have he (j : ℕ) : μ.real (W.H.move (j*s) ⁻¹' miss W s t) ≤ error W s t := by
    rw [(W.hor _).measureReal_preimage (Defect.measurable W _ _).nullMeasurableSet]
    exact le_rfl
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.range N) (fun j _ ↦ he j)

omit [IsFiniteMeasure μ] in
theorem faults_le (W : Axes μ) (s t : ℝ) (N : ℕ) :
    μ.real (faults W s t N) ≤ 2*N*error W s t := by
  have hh := failed_le W (-s) (-t) N
  rw [symmetric] at hh
  exact (measureReal_union_le ..).trans ((add_le_add (failed_le W s t N) hh).trans_eq (by ring))

end PathCost
end Riding
end Defect
end PMix.Fixed
