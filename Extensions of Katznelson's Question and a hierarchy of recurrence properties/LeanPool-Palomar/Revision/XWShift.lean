module
public import Revision.XWVector

/-! Invariance is required only under shifts divisible by the chosen modulus. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {T : System X} {r : ℤ}

def Respects (T : System X) (μ : Measure X) (r : ℤ) :=
  ∀ n : ℤ, MeasurePreserving (T (n*r)) μ μ

def move (T : System X) (a : ℤ) (f : C(X,UnitAddCircle)) : C(X,UnitAddCircle) :=
  ⟨f ∘ T a,f.continuous.comp (T.cont _)⟩

def inc (T : System X) (a : ℤ) (f : C(X,UnitAddCircle)) := move T a f - f

theorem sum_shift (h : Respects T μ r) (n : ℤ) (f : C(X,UnitAddCircle)) :
    (∫ x, e (move T (n*r) f x) ∂μ) = ∫ x, e (f x) ∂μ := by
  have hh := h n
  have he := integral_map hh.measurable.aemeasurable
    ((ce.comp f.continuous).aestronglyMeasurable (μ:=μ.map (T (n*r))))
  rw [hh.map_eq] at he
  exact he.symm

theorem inc_shift (h : Respects T μ r) (i j : ℤ) (f : C(X,UnitAddCircle)) :
    (∫ x, e (inc T ((j-i)*r) f x) ∂μ) =
    ∫ x, e (move T (j*r) f x - move T (i*r) f x) ∂μ := by
  rw [← sum_shift h i (inc T _ f)]
  apply integral_congr_ae
  filter_upwards with x
  change e (f (T _ (T _ x)) - f _) = e (f _ - f _)
  rw [← T.add,sub_mul,sub_add_cancel]


end Katznelson.Lifting.Averaging.Phase
end
