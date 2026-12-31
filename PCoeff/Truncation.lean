module

public import PCoeff.TraceIntegral
public import PCoeff.PairIntegral

/-! # A localized bound for a symmetric pair kernel -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}


/-- Truncate one side at the square of the marginal. The support of the
truncation remains compact, so the covering sets need not depend
measurably on the first variable. -/
def trunc (g : Space d → Space d → ℝ) (F : Space d → ℝ) (x y : Space d) :=
  min (F x ^ 2) (g x y)

variable {F : Space d → ℝ} {g : Space d → Space d → ℝ} {V : ℝ}

theorem trunc_le (hn : ∀ x y, 0 ≤ g x y) (hs : ∀ x y, g x y = g y x) (hg : ∀ x y, g x y ≤ F x * F y)
    (x y : Space d) :
    g x y ≤ trunc g F x y + trunc g F y x := by
  unfold trunc
  rw [← hs x y]
  rcases min_choice (F x ^ 2) (g x y) with hx|hx <;>
    rcases min_choice (F y ^ 2) (g x y) with hy|hy <;>
    rw [hx,hy] <;> linarith only [hn x y,hg x y,sq_nonneg (F x),sq_nonneg (F y),
      sq_nonneg (F x-F y)]

structure PairEstimate (g : Space d → Space d → ℝ) (F : Space d → ℝ) (R V : ℝ) : Prop where
  gc : Continuous (Function.uncurry g)
  fc : Continuous F
  gn : ∀ x y, 0 ≤ g x y
  symm : ∀ x y, g x y = g y x
  le : ∀ x y, g x y ≤ F x * F y
  support : ∀ x y, g x y ≠ 0 → ‖x‖+1 ≤ R
  cover : ∀ x, ∃ U : Set (Space d), MeasurableSet U ∧ volume U ≠ ⊤ ∧ volume.real U ≤ V ∧
    ∀ y, g x y ≠ 0 → y ∈ U

namespace PairEstimate
variable (H : PairEstimate g F R V)
include H

theorem vanish {x y : Space d} (hx : R < ‖x‖ ∨ R < ‖y‖) : g x y = 0 := by
  by_contra he
  obtain hx | hy := hx
  · linarith [H.support x y he]
  linarith [H.support y x (by rw [← H.symm]; exact he)]

omit H in
theorem trunc_zero {x y : Space d} (h : g x y = 0) : trunc g F x y = 0 :=
  by rw [trunc,h,min_eq_right (sq_nonneg _)]

theorem trunc_cont : Continuous (Function.uncurry (trunc g F)) :=
  (H.fc.comp continuous_fst |>.pow 2).min H.gc

theorem trunc_prod :
    Integrable (Function.uncurry (trunc g F)) (volume.prod volume) := by
  refine compact_Fubini H.trunc_cont R R ?_
  intro x y h
  exact ⟨le_of_not_gt fun h' ↦ h (trunc_zero (H.vanish (.inl h'))),
    le_of_not_gt fun h' ↦ h (trunc_zero (H.vanish (.inr h')))⟩

theorem slice (x : Space d) : Integrable (trunc g F x) volume := by
  refine loc_int ?_ R ?_
  · exact H.trunc_cont.comp (show Continuous (fun y : Space d ↦ (x,y)) by fun_prop)
  exact fun _ hy ↦ trunc_zero (H.vanish (.inr hy))

theorem swapped (x : Space d) : Integrable (fun y ↦ trunc g F y x) volume := by
  refine loc_int ?_ R ?_
  · exact H.trunc_cont.comp (show Continuous (fun y : Space d ↦ (y,x)) by fun_prop)
  exact fun _ hy ↦ trunc_zero (H.vanish (.inl hy))

end PairEstimate

end Radial

end PMix.Fixed
