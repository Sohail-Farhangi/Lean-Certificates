module

public import PCoeff.Perturb
public import PCoeff.CommonRate

/-! # Passing from one near equality to a uniform estimate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Radial.Band
variable {i j : Fin k} {t : ℝ}

open Pressure.Gauge
variable {H : Matrix (Fin k) (Fin k) ℝ}

variable {X : Type} (W : ℝ → Window (Gaps r A J) X) {b B t' : ℝ} {j₀ : ℕ}

variable {D u β R h : ℝ}


def Sample (r : Rows (Fin k)) (u : ℝ) (c : Block r A J 1)
    (w v : Block r A J n) (R e : ℝ) :=
  ∃ F : Matrix (Fin k) (Fin k) ℤ, (∀ i j, |(F i j:ℝ)| ≤ R) ∧
    (∀ i j, |realForm r u c F i j| ≤ u*R) ∧
    ∃ x ∈ tile v, ∃ y ∈ reverseTile w, |y ⬝ᵥ (realForm r u c F *ᵥ x)| ≤ u*R*e

include C hs in
theorem spread {c : Block r A J 1} {w v : Block r A J n}
    (hu : 0 < u) (hR : 0 ≤ R) (h : Sample r u c w v R t')
    (ht : t' ≤ t^2) {L K : ℝ} (hb : 1 + k^2*(L+K) ≤ B) (hB : 1 ≤ B)
    (hw : ∀ x ∈ tile v, ∀ y ∈ tile v, ‖x-y‖ ≤ L*t^2)
    (hv : ∀ x ∈ reverseTile w, ∀ y ∈ reverseTile w, ‖x-y‖ ≤ K*t^2)
    (hD : R*B ≤ D) : ExactForm r u c w v D t := by
  obtain ⟨F,hF,hH,z,hz,z',hz',hh⟩ := h
  refine ⟨F,fun i j ↦ (hF i j).trans ((le_mul_of_one_le_right hR hB).trans hD),?_⟩
  intro x hx y hy
  have hr := mul_nonneg hu.le hR
  refine (perturb (z:=z) hH hr (bound_simplex hx.2)
    (norm_of_base hs (reverse_inside C hs w hz'))).trans ?_
  refine (add_le_add (hh.trans (mul_le_mul_of_nonneg_left ht hr))
    (mul_le_mul_of_nonneg_left (add_le_add (hw _ hx _ hz) (hv _ hy _ hz')) (by positivity :
      0 ≤ (k:ℝ)^2*(u*R)))).trans ?_
  have ha := (mul_le_mul_of_nonneg_left hb hR).trans hD
  linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hu.le (sq_nonneg t))]

end Return

end PMix.Fixed
