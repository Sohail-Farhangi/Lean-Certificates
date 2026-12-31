module

public import PCoeff.Volumes
public import PCoeff.StopScales

/-! # Small balls on a projected section -/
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
variable {ι α : Type*} [Fintype ι] {P : Law ι} {G : Gauge α} {y : ι → Space d}
  {B A L p δ V : ℝ} {j n q : ℕ}


structure Plane (G : Gauge α) (d : ℕ) where
  tile : ∀ {q}, Word α q → Set (Space d)
  D : ℝ
  a : ℝ
  Z : ℝ
  bound : 0 ≤ D
  positive : 0 < a
  constant : 0 ≤ Z
  diameter : ∀ {q} (w : Word α q), ∀ x ∈ tile w, ∀ y ∈ tile w,
    ‖x-y‖ ≤ D * exp (-a*q)
  volume : ∀ {q} (E : Set (Word α q)) (x : Space d) (R : ℝ), 0 < R →
    (∀ w ∈ E, ∀ y ∈ tile w, ‖y-x‖ ≤ R) → G.mass E G.b ≤ Z*R^(d-1)

open Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {W : ℝ → Window α X}

def from_section (T : Volumes μ G W) (u : ℝ) (l : ℕ → ℤ)
    (Y : X → Space d) (tile : ∀ {q}, Word α q → Set (Space d))
    (D a Z : ℝ) (hD : 0 ≤ D) (ha : 0 < a) (hZ : 0 ≤ Z)
    (diam : ∀ {q} (w : Word α q), ∀ x ∈ tile w, ∀ y ∈ tile w,
      ‖x-y‖ ≤ D * exp (-a*q))
    (reads : ∀ q x, Y x ∈ tile (block (W u) q (l q) x))
    (ball : ∀ x : Space d, ∀ R : ℝ, 0 < R → μ.real {i | ‖Y i-x‖ ≤ R} ≤ Z*R^(d-1)) :
    Plane G d where
  tile := tile
  D := D
  a := a
  Z := T.hi*Z
  bound := hD
  positive := ha
  constant := mul_nonneg T.pos'.le hZ
  diameter := diam
  volume := by
    intro q E x R hR he
    refine (T.above u _ (l q) E).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (measureReal_mono ?_) (ball x R hR)) T.pos'.le
    exact fun i hi ↦ he _ hi _ (reads q i)

end Radial

end PMix.Fixed
