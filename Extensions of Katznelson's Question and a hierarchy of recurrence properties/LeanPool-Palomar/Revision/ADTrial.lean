module
public import Revision.ADInduction

/-! Norm tests with a shift model of the interval correlations. A bounded readout allows fixed multipliers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial
namespace Degree

open Weight
structure Trial (V : Times) where
  E : Type
  norm : NormedAddCommGroup E
  inner : InnerProductSpace ℝ E
  x : ℤ → E
  L : E
  ordinary : Ordinary x L
  m : Model V
  gram : ∀ a c : ℤ, Tendsto
    (fun k => (block k).avg (fun n => ⟪x (n+a),x (n+c)⟫)) atTop
    (𝓝 ⟪m.orbit a,m.orbit c⟫)

attribute [instance] Trial.norm Trial.inner

variable {V : Times} {ι : Type} [Fintype ι]

def Win (t : ι → Trial V) :=
  Matched (fun i => (t i).x) (fun i => (t i).L) V

def Read {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (x : ℤ → F) (f : ℤ → G) :=
  ∃ φ : F →L[ℝ] G, ∀ n, f n = φ (x n)

theorem Read.avg {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x : ℤ → F} {f : ℤ → G}
    (φ : F →L[ℝ] G) (h : ∀ n, f n = φ (x n)) (α : Weight) :
    α.avg f = φ (α.avg x) := by
  simp only [Weight.avg,h,map_sum,map_smul]

theorem finite_tolerance {P : ι → ℝ → Prop}
    (h : ∀ i, ∃ ε : ℝ, 0 < ε ∧ P i ε)
    (mono : ∀ i a b, a ≤ b → P i b → P i a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, P i ε := by
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, P i ε := by
    apply eventually_all.mpr
    intro i
    obtain ⟨a,ha,hh⟩ := h i
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with b hb
    exact mono _ _ _ (le_of_lt hb) hh
  exact ((eventually_mem_nhdsWithin.and he).exists)

end Degree

end Katznelson.Lifting.Averaging
end
