module
public import Revision.ZMaximal
public import Mathlib.Order.Filter.Germ.Basic

/-! Use germs along the almost-everywhere filter so the algebra laws are literal equalities. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
def scalar (l : Filter Ω) : ℝ →+* l.Germ ℝ where
  toFun c := Germ.const c
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

scoped instance germAlg (l : Filter Ω) : Algebra ℝ (l.Germ ℝ) :=
  (scalar l).toAlgebra

def bounded (μ : Measure Ω) : Subalgebra ℝ ((ae μ).Germ ℝ) where
  carrier := {x | ∃ f : Ω → ℝ, Measurable f ∧ (∃ c : ℝ, ∀ a, ‖f a‖ ≤ c) ∧ ↑f = x}
  algebraMap_mem' := fun c => ⟨fun _ => c,measurable_const,⟨‖c‖,fun _ => le_rfl⟩,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,⟨c,hc⟩,rfl⟩ ⟨g,hg,⟨d,hd⟩,rfl⟩
    exact ⟨f+g,hf.add hg,⟨c+d,fun a => (norm_add_le _ _).trans (add_le_add (hc a) (hd a))⟩,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,⟨c,hc⟩,rfl⟩ ⟨g,hg,⟨d,hd⟩,rfl⟩
    refine ⟨f*g,hf.mul hg,⟨c*d,fun a => ?_⟩,rfl⟩
    exact (norm_mul_le _ _).trans (mul_le_mul (hc a) (hd a) (norm_nonneg _) ((norm_nonneg _).trans (hc a)))

abbrev B (μ : Measure Ω) := ↥(bounded μ)
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
