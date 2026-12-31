module

public import PCoeff.SiteAppend
public import PCoeff.CylPack

/-! # Two projective charts and the contracting column -/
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


/-- The forward word acts on widths and its dual acts in reverse order.
All norms use ambient (not projective tangent) coordinates. -/
structure Charts (G : Gauge α) (d : ℕ) where
  F : Plane G d
  R : Plane G d
  X : Set (Space d)
  Y : Set (Space d)
  x₀ : Space d
  y₀ : Space d
  xmem : x₀ ∈ X
  ymem : y₀ ∈ Y
  forward : ∀ {q}, Word α q → Space d → Space d
  reverse : ∀ {q}, Word α q → Space d → Space d
  f_unit : ∀ w : Word α 0, ∀ z ∈ X, forward w z = z
  f_range : ∀ {q} (w : Word α q), ∀ z ∈ X, forward w z ∈ X ∩ F.tile w
  r_range : ∀ {q} (w : Word α q), ∀ z ∈ Y, reverse w z ∈ Y ∩ R.tile w
  f_add : ∀ {q r} (u : Word α q) (w : Word α r), ∀ z ∈ X,
    forward (Fin.append u w) z = forward u (forward w z)
  r_add : ∀ {q r} (u : Word α q) (w : Word α r), ∀ z ∈ Y,
    reverse (Fin.append u w) z = reverse w (reverse u z)
  H : ℝ
  U : ℝ
  C : ℝ
  ge : 1 ≤ C
  f_slice : Slice (fun x : X ↦ x.val) H U
  r_slice : Slice (fun y : Y ↦ y.val) H U
  inverse : ∀ {q} (w : Word α q), ∀ x ∈ X, ∀ z ∈ X,
    dist x z ≤ C * exp (2 * G.roof q w) * dist (forward w x) (forward w z)
  mat : ∀ {q}, Word α q → Space d →ₗ[ℝ] Space d
  vol : ∀ {q} (w : Word α q), MeasurePreserving (mat w) volume volume
  norm : ∀ {q} (w : Word α q) z, ‖mat w z‖ ≤ C * exp (G.roof q w) * ‖z‖
  thin : ∀ {q} (w : Word α q), ∀ z ∈ Y,
    ‖mat w (reverse w z)‖ ≤ C * exp (-(G.roof q w))
  scale : ∀ {q}, Word α q → Space d → ℝ
  map : ∀ {q} (w : Word α q), ∀ z ∈ X, mat w z = scale w z • forward w z
  size : ∀ {q} (w : Word α q), ∀ z ∈ X,
    scale w z ∈ Icc (exp (G.roof q w) / C) (C * exp (G.roof q w))

end Radial

end PMix.Fixed
