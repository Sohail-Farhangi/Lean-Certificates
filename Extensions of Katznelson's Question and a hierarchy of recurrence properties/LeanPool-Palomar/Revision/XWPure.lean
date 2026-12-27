module
public import Revision.XWVector
public import Revision.XWKills

/-! Closed Fourier conditions and the simultaneous divisibility property of the path. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetrizableSpace X] {T : System X} {x : X}

def Pure (f : C(X,UnitAddCircle)) : Set (ProbabilityMeasure X) :=
  {μ | (∫ y, e (f y) ∂(μ : Measure X)) = 0 ∨ (∫ y, ‖f y‖ ∂(μ : Measure X)) = 0}

def Across {I : Type} (v : ℤ → I → ℤ) :=
  ∀ m : ℕ, 0 < m → ∃ b : ℤ, ∀ n i, (m:ℤ) ∣ v (b+n*m) i

omit [MetrizableSpace X] in
theorem closed_pure (f : C(X,UnitAddCircle)) : IsClosed (Pure f) := by
  let g := wave f
  let R : C(X,ℝ) := ⟨fun x => (g x).re,Complex.continuous_re.comp g.continuous⟩
  let I : C(X,ℝ) := ⟨fun x => (g x).im,Complex.continuous_im.comp g.continuous⟩
  let B : C(X,ℝ) := ⟨fun x => ‖f x‖,f.continuous.norm⟩
  let C (a : C(X,ℝ)) := {μ : ProbabilityMeasure X | ∫ x, a x ∂(μ : Measure X) = 0}
  have h (a : C(X,ℝ)) : IsClosed (C a) :=
    isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap a) continuous_const
  suffices he : Pure f = C R ∩ C I ∪ C B by rw [he]; exact ((h R).inter (h I)).union (h B)
  ext μ
  have hi : Integrable g (μ : Measure X) := g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  change ((∫ x, g x ∂(μ : Measure X)) = 0 ∨ _) ↔
    ((∫ x, (g x).re ∂(μ : Measure X)) = 0 ∧ (∫ x, (g x).im ∂(μ : Measure X)) = 0) ∨ _
  rw [show (∫ x, (g x).re ∂(μ : Measure X)) = (∫ x, g x ∂(μ : Measure X)).re from
    Complex.reCLM.integral_comp_comm hi,
    show (∫ x, (g x).im ∂(μ : Measure X)) = (∫ x, g x ∂(μ : Measure X)).im from
    Complex.imCLM.integral_comp_comm hi]
  exact or_congr (by simp [Complex.ext_iff]) Iff.rfl


end Katznelson.Lifting.Averaging.Phase
end
