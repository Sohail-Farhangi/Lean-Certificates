module

public import PMix.BundleRoof
public import PMix.FigureRows
public import PMix.SlidePair

/-! # Measurable families of geometric layouts -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.RoofMap Set MeasureTheory Filter
open scoped Matrix Topology Fin.CommRing
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

theorem along {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {E : Type*} [MeasurableSpace E] {f : Ω → α → E} {a : Ω → α}
    (h : ∀ i, Measurable (fun u ↦ f u i)) (ha : Measurable a) :
    Measurable (fun u ↦ f u (a u)) := by
  have hm : Measurable (fun x : Ω × α ↦ f x.1 x.2) :=
    measurable_from_prod_countable_left h
  exact hm.comp (measurable_id.prodMk ha)

theorem position_cont {α : Type*} [DecidableEq α] (l : List α) (i : α) :
    Continuous (fun x : α → ℝ ↦ position l x i) := by
  induction l with
  | nil => simp [position,continuous_const]
  | cons j l ih =>
    by_cases h : i = j
    · simp [position,h,continuous_const]
    simp only [position,ite_eq_right h]
    exact (continuous_apply j).add ih

structure Canopy (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) where
  w : Ω → Fin (n+1) → ℝ
  r : Ω → Fin (n+1) → ℝ
  gear : ∀ u, Layout (w u) (r u)
  mw : Measurable w
  mr : Measurable r

namespace Canopy
variable [NeZero n] (M : Canopy Ω n)

abbrev rows (u : Ω) := (M.gear u).rows

omit [NeZero n] in
theorem widths (i : Fin (n+1)) : Measurable (fun u ↦ M.w u i) :=
  (measurable_pi_apply i).comp M.mw

omit [NeZero n] in
theorem heights (i : Fin (n+1)) : Measurable (fun u ↦ M.r u i) :=
  (measurable_pi_apply i).comp M.mr

omit [NeZero n] in
theorem ends (l : List (Fin (n+1))) (i : Fin (n+1)) :
    Measurable (fun u ↦ position l (M.w u) i) :=
  (position_cont l i).measurable.comp M.mw

end Canopy
end PMix.Reversal.Figure
