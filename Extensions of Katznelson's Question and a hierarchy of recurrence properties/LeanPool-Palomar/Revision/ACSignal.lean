module
public import Revision.ADTrial
public import Mathlib.MeasureTheory.Function.Holder

/-! Bounded measurable complex representatives and complex L² with its real Hilbert structure. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree
open scoped ComplexConjugate
namespace Clock

structure Signal (Z : Process) where
  val : Z.Y → ℂ
  meas : Measurable val
  bound : ∃ c : ℝ, ∀ y, ‖val y‖ ≤ c

abbrev Space (Z : Process) := Lp ℂ 2 Z.μ
variable {Z : Process}

namespace Signal
instance : CoeFun (Signal Z) fun _ => Z.Y → ℂ := ⟨Signal.val⟩

def const (Z : Process) (a : ℂ) : Signal Z :=
  ⟨fun _ => a,measurable_const,⟨‖a‖,fun _ => le_rfl⟩⟩

def pair (a c : Signal Z) : Signal Z where
  val y := a y * c y
  meas := a.meas.mul c.meas
  bound := by
    obtain ⟨x,hx⟩ := a.bound
    obtain ⟨y,hy⟩ := c.bound
    exact ⟨x*y,fun i => (norm_mul _ _).trans_le
      (mul_le_mul (hx i) (hy i) (norm_nonneg _) ((norm_nonneg _).trans (hx i)))⟩

def bar (a : Signal Z) : Signal Z where
  val y := conj (a y)
  meas := Complex.conjCLE.continuous.measurable.comp a.meas
  bound := by simpa only [Complex.norm_conj] using a.bound

def turn (a : Signal Z) (k : ℤ) : Signal Z where
  val y := a (Z.R k y)
  meas := a.meas.comp (Z.mp k).measurable
  bound := by obtain ⟨c,h⟩ := a.bound; exact ⟨c, fun _ => h _⟩

theorem mem (a : Signal Z) (p : ℝ≥0∞) : MemLp a.val p Z.μ := by
  obtain ⟨c,h⟩ := a.bound
  exact MemLp.of_bound a.meas.aestronglyMeasurable c (ae_of_all _ h)

def vec (a : Signal Z) : Space Z := (a.mem 2).toLp a.val
theorem ae (a : Signal Z) : (a.vec : Z.Y → ℂ) =ᵐ[Z.μ] a.val :=
  (a.mem 2).coeFn_toLp

@[ext] theorem ext {a b : Signal Z} (he : ∀ y, a y = b y) : a = b := by
  cases a; cases b; congr; exact funext he

end Signal
end Clock

end Katznelson.Lifting.Averaging
end
