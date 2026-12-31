module

public import PCoeff.Excision
public import PCoeff.LateVisit
public import PCoeff.FromModels
public import PCoeff.ClassFormula

/-! # The pressure identity from itineraries and calibrated schedules -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

open Radial Radial.Upper Pressure
namespace Section
variable (S : Section k) (R : Orders k)

def Avoidance (T : Atlas S.gauge k) : Prop :=
  ∃ Bad : Set (Space k), dimH Bad ≤ ENNReal.ofReal (rhs (k:=k) S.gauge.a) ∧
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ π ∈ R, ∀ y ∈ lengths π false (pm u), y ∉ Bad →
      ∃ x, itinerary T y x ∧
        ∀ n : ℕ, 0 < n → ∀ w ∉ (S.tests u).allow n, ∀ᶠ j in atTop, tail x j n ≠ w

theorem exclude (T : Atlas S.gauge k) (h : S.Avoidance R T) : S.Excision R T := by
  obtain ⟨s,hs,h⟩ := h
  refine ⟨s,hs,?_⟩
  filter_upwards [h] with u hu n hn F hF π hπ y hy
  by_cases he : y ∈ s
  · exact Or.inl he
  obtain ⟨x,hx,h⟩ := hu π hπ y hy he
  exact Or.inr (late_mem T hx F fun w hw ↦ h n hn w (hF hw))

theorem by_coding (hk : 2 ≤ k) (hπ : π ∈ R)
    (T : Atlas S.gauge k) (A : Charts S.gauge k)
    (h : S.Avoidance R T) (l : S.Calibration A π g) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      inClass R g (both u) = inClass R false (pm u) ∧
      (inClass R false (pm u)).toReal = rhs (k:=k) (S.p u) :=
  S.class_formula R (by omega) (S.from_excision R hk T (S.exclude R T h))
    (S.from_models R (by omega) hπ A l)

end Section

end PMix.Fixed
