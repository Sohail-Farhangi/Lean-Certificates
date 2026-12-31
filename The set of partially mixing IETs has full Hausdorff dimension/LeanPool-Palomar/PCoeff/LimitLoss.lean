module

public import PCoeff.ScheduleDim

/-! # Sending the prescription losses to zero -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Charts
open Site
variable (A : Charts G d) {D : ι → Site α} {l m : List ι} {n : ℕ}

variable {A} {M : ℕ} {W B ε K : ℝ}

variable {S : ℕ → Site α} (R : Schedule A S p ε W B)

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {X : Ω → Space d}
  {z : Ω → Choices S} {s : Set (Space d)}


structure Model (A : Charts G d) (p ε : ℝ) (s : Set (Space d)) where
  S : ℕ → Site α
  W : ℝ
  B : ℝ
  R : Schedule A S p ε W B
  paths : Type
  [meas : MeasurableSpace paths]
  ν : Measure paths
  [prob : IsProbabilityMeasure ν]
  X : paths → Space d
  z : paths → Choices S
  law : Tracks A S ε ν X z
  outcome : ∀ u, X u ∈ s

attribute [instance] Model.meas Model.prob

theorem models_dimension (hd : 1 ≤ d) (hM : Depth A M)
    (ht : Tilt G M p) (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), Nonempty (Model A p ε s)) :
    ENNReal.ofReal (Section.rhs (k:=d) p) ≤ dimH s := by
  have hc : Continuous (fun ε : ℝ ↦ ENNReal.ofReal (Section.rhs (k:=d) p - 10*M*ε)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hh : ENNReal.ofReal (Section.rhs (k:=d) p - 10*M*(0:ℝ)) ≤ dimH s := by
    refine le_of_tendsto (hc.continuousWithinAt (x:=0) (s:=Ioi 0)) ?_
    filter_upwards [h] with ε hε
    obtain ⟨Q⟩ := hε
    exact schedule_dimension Q.R hd hM ht Q.law Q.outcome
  simpa only [mul_zero,sub_zero] using hh

end Charts

end Radial

end PMix.Fixed
