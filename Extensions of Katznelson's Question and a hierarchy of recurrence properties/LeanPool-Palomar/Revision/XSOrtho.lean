module
public import Revision.ATower
public import Revision.XI2Join
public import Revision.AJZero

/-! Set integrals detect orthogonality and extend over generated sigma algebras up to null sets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight

theorem generated_zero {X : Type} [m : MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hi : Integrable f μ) {E : Set (Set X)} (he : IsSetRing E) (hu : Set.univ ∈ E)
    (hm : ∀ A ∈ E, MeasurableSet A)
    (h : ∀ A ∈ E, ∫ z in A, f z ∂μ = 0) :
    ∀ A, MeasurableSet[MeasurableSpace.generateFrom E] A → ∫ z in A, f z ∂μ = 0 := by
  have hl : MeasurableSpace.generateFrom E ≤ m := MeasurableSpace.generateFrom_le hm
  have hz : ∫ z, f z ∂μ = 0 := by simpa using h _ hu
  apply MeasurableSpace.induction_on_inter (C:=fun A _ => ∫ z in A, f z ∂μ = 0)
    rfl he.isSetSemiring.isPiSystem
  · simp
  · exact h
  · intro A hA hh
    rw [setIntegral_compl (hl _ hA) hi,hz,hh,sub_zero]
  intro s hs hm' hh
  rw [integral_iUnion (fun i => hl _ (hm' i)) hs hi.integrableOn]
  simp [hh]

theorem orthogonal_event {P Z : Plane} (q : QuotientMap P Z) (x : P.H)
    (h : ∀ y, ⟪x,q.pull y⟫ = 0)
    {A : Set Z.X} (ha : MeasurableSet A) :
    ∫ z in q.f ⁻¹' A, x z ∂P.μ = 0 := by
  have eq : q.pull (indicatorConstLp 2 ha (measure_ne_top Z.μ _) 1) =
      indicatorConstLp 2 (q.mp.measurable ha) (measure_ne_top P.μ _) 1 := by
    apply Lp.ext
    refine (q.pull_ae _).trans (EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm)
    exact q.mp.quasiMeasurePreserving.ae (indicatorConstLp_coeFn (c:=(1:ℝ)))
  rw [← L2.inner_indicatorConstLp_one (q.mp.measurable ha) (measure_ne_top _ _) x,← eq,
    real_inner_comm,h]


end Katznelson.Lifting.Averaging
end
