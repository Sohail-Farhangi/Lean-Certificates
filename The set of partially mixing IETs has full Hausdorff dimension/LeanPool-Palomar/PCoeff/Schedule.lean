module

public import PCoeff.ToSample

/-! # An infinite schedule and its prefix comparison -/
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


def initial (S : ℕ → Site α) (k : ℕ) (i : Fin k) := S i.val

def restriction (S : ℕ → Site α) (k : ℕ) (x : Choices S) : Choices (initial S k) :=
  fun i ↦ x i.val

def beginWord (S : ℕ → Site α) (k : ℕ) (x : Choices (initial S k)) :=
  run (initial S k) x (List.finRange k)

/-- The allowed per-site losses and inverse-branch geometry. -/
structure Schedule (A : Charts G d) (S : ℕ → Site α) (p ε W B : ℝ) where
  e : ℕ → ℝ
  tariff : Tariff S G p e
  budget : ∀ k, ∑ i ∈ Finset.range k, e i ≤ ε * k
  nonneg : 0 ≤ ε
  gap : Gap A S W B
  wn : 0 ≤ W
  bn : 0 ≤ B
  lengths : ∀ i, ((S i).len:ℝ) ≤ B

variable {S : ℕ → Site α} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {X : Ω → Space d} {z : Ω → Choices S}

def name (z : Ω → Choices S) (k : ℕ) (x : Choices (initial S k)) :=
  {u | restriction S k (z u) = x}

structure Tracks (A : Charts G d) (S : ℕ → Site α) (ε : ℝ)
    (ν : Measure Ω) (X : Ω → Space d) (z : Ω → Choices S) : Prop where
  meas : Measurable X
  reads : ∀ u k, X u ∈ A.F.tile (beginWord S k (restriction S k (z u)))
  cost : ∀ k x, ν.real (name z k x) ≤ exp (ε*k) * (sample (initial S k)).w x

end Charts

end Radial

end PMix.Fixed
