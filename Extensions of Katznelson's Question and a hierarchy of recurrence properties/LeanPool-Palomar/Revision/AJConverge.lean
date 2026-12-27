module
public import Revision.AJApp
public import Revision.AJError

/-! Tensor products of bounded measurable functions converge in integral along the same subsequence. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining
variable {Z : Process} [TopologicalSpace Z.Y] [MetrizableSpace Z.Y] [CompactSpace Z.Y] [BorelSpace Z.Y]

theorem converge {ν : ProbabilityMeasure (Path Z)} {φ : ℕ → ℕ}
    (hν : ∀ p, ν.map (fun z => z p) = law Z)
    (hw : Tendsto (fun n => stage Z (φ n)) atTop (𝓝 ν))
    (w : Word Z) (g : Path Z → ℂ) (hg : Continuous g) :
    Tendsto (fun i => ∫ z, g z * read w z ∂(stage Z (φ i) : Measure (Path Z))) atTop
      (𝓝 (∫ z, g z * read w z ∂(ν : Measure (Path Z)))) := by
  induction w generalizing g with
  | nil =>
    simp only [read,mul_one]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hw
      (BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩)
  | cons l w ih =>
    obtain ⟨p,f⟩ := l
    obtain ⟨c,hc,hb⟩ := read_amp w g hg
    let H (z : Path Z) := g z * read w z
    have hH : Measurable H := hg.measurable.mul (read_meas _)
    let J (a : Signal Z) (P : ProbabilityMeasure (Path Z)) :=
      ∫ z, H z * a (z p) ∂(P : Measure (Path Z))
    have eq (z : Path Z) : g z * read ((p,f)::w) z = H z * f (z p) := by
      rw [read]; unfold H; ring
    simp_rw [eq]
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨a,ha,h⟩ := app f (div_pos (show 0 < ε/4 by positivity) hc)
    have small (P : ProbabilityMeasure (Path Z)) (hP : P.map (fun z => z p) = law Z) :
        dist (J f P) (J a P) ≤ ε/4 :=
      (error hP hH hc hb f a).trans ((mul_le_mul_of_nonneg_left h hc.le).trans_eq
        (mul_div_cancel₀ _ hc.ne'))
    have hi : Tendsto (fun i => J a (stage Z (φ i))) atTop (𝓝 (J a ν)) := by
      have h' := ih (fun z => g z * a (z p)) (hg.mul (ha.comp (continuous_apply _)))
      have e (z : Path Z) : g z * a (z p) * read w z = H z * a (z p) := mul_right_comm _ _ _
      simp_rw [e] at h'
      exact h'
    filter_upwards [Metric.tendsto_nhds.mp hi _ (show 0 < ε/4 by positivity)] with i hi'
    let P := stage Z (φ i)
    change dist (J f P) (J f ν) < ε
    change dist (J a P) (J a ν) < ε/4 at hi'
    exact (dist_triangle _ (J a P) _).trans_lt (by
      linarith [small P (stage_coord _ _ _),dist_triangle_right (J a P) (J f ν) (J a ν),
        small ν (hν p)])
end Joining

end Katznelson.Lifting.Averaging
end
