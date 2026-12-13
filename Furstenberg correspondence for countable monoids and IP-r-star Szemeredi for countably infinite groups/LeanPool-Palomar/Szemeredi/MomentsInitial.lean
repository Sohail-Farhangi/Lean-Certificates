module

public import Szemeredi.MomentsBoxes
public import Szemeredi.GraphRestrict

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward Set TopologicalSpace
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction box)

variable {Ω J X S : Type*} [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {j : J}

variable [Fintype J] [Semigroup S] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
  {D : FaceAction S J X} {ν : ProbabilityMeasure (Cell J X)}
  {q : Ultrafilter S} {z : Ω → Pair J X}
  (hz : MeasurePreserving z μ (Szemeredi.Graph.limit q (D.motion.graph ν) : Measure (Pair J X)))


/-! ## Starting the moment induction

Only the input cells in the selected list have to be proper. Thus an
arbitrary origin witness is allowed when the origin carries no test. -/

variable {I A : Type*} [Fintype I] [Fintype A] {E : FaceAction S A X}
  {ρ : ProbabilityMeasure (Cell A X)} (hE : E.consistent ρ) (hρ : E.motion.Sends ρ ρ q)

include hz in
theorem projected_stationary (π : A → J)
    (hp : MeasurePreserving (fun c : Cell J X => c ∘ π) (ν : Measure (Cell J X)) (ρ : Measure (Cell A X)))
    (hc : ∀ s a, D.act s (π a) = E.act s a)
    {f : Cell A X → ℝ} (hf : Measurable[((E.proper hE).join hρ).factor] f) :
    ∀ᵐ t ∂μ, f ((z t).1 ∘ π) = f ((z t).2 ∘ π) := by
  have mp := (FaceAction.project (D := D) (E := E) q π hp hc).comp hz
  have hcut : ∀ r : ℚ, ∀ᵐ t ∂μ,
      f ((z t).1 ∘ π) < (r : ℝ) ↔ f ((z t).2 ∘ π) < (r : ℝ) := by
    intro r
    have h := (show ((E.proper hE).join hρ).agreed (f ⁻¹' Iio (r : ℝ)) from
      hf measurableSet_Iio).2
    exact mp.quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr hcut] with t ht
  by_contra he
  rcases lt_or_gt_of_ne he with hl | hr
  · obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn hl
    exact h₂.not_gt ((ht r).mp h₁)
  · obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn hr
    exact h₂.not_gt ((ht r).mpr h₁)

include hz in
theorem initial (π : I → A → J)
    (hp : ∀ i, MeasurePreserving (fun c : Cell J X => c ∘ π i) (ν : Measure (Cell J X)) (ρ : Measure (Cell A X)))
    (hc : ∀ i s a, D.act s (π i a) = E.act s a)
    (f : I → Cell A X → ℝ)
    (hf : ∀ i, Measurable[((E.proper hE).join hρ).factor] (f i)) :
    ∀ᵐ t ∂μ, (∏ i, f i ((z t).1 ∘ π i)) = ∏ i, f i ((z t).2 ∘ π i) := by
  filter_upwards [ae_all_iff.mpr fun i =>
    projected_stationary hz hE hρ (π i) (hp i) (hc i) (hf i)] with t ht
  exact Finset.prod_congr rfl fun i _ => ht i

end Szemeredi.Moments.Grid
