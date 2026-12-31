module

public import PCoeff.TrovePools

/-! # Only heights on the observed segment are needed -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


namespace Trove
variable {F₀ : Fin k → ℝ}


def Guard (D T : ℝ) (p : Rows (Fin k)) (l : List (Arrow (Fin k))) (x z : Fin k → ℝ) :=
  ∀ ⦃q v y⦄, v <+: l → Walk p v q → Widths v x y → Safe D T y (height q (undo v z))

theorem Guard.first (hc : Guard D T p l x z) (hx : ∀ i, 0 < x i) : Safe D T x (height p z) := by
  have h := hc (v:=[]) List.nil_prefix (.nil p) (show Widths [] x x from ⟨hx,rfl⟩)
  simpa [undo,product] using h

theorem Guard.next (hc : Guard D T p (e::l) x z) (he : Step p e q)
    (hx : WidthStep e x y) : Guard D T q l y (undo [e] z) := by
  intro r v u hv hw hm
  have ht : (e::v) <+: e::l := by
    obtain ⟨a,rfl⟩ := hv
    exact ⟨a,rfl⟩
  have hh := hc ht (.cons he hw) ⟨y,hx,hm⟩
  have ha : Walk p [e] q := .cons he (.nil q)
  rwa [show e::v = [e]++v from rfl,undo_append ha hw] at hh

end Trove
end Bank
end Traverse
end PMix.Fixed
