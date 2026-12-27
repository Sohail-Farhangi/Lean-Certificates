module
public import Revision.ZMJDrift
public import Revision.YQPoint

/-! Events seen by every algebra containing all polynomial coordinates up to a sufficiently high degree form a generating intersection family. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
open Polynomial Degree Clock Joining
open Fibres
variable {Z : Process} {J : Law Z} {V : Times}
abbrev PathB (J : Law Z) := B (J.ξ : Measure (Joining.Path Z))
abbrev PathBase (J : Law Z) := Base (B.state (J.ξ : Measure (Joining.Path Z)))

def Sees (J : Law Z) (d : ℕ) (Y : PathBase J) : Prop :=
  ∀ p : Poly, p.natDegree ≤ d+1 → ∀ x, B.pull (J.coord p) x ∈ Y.S

def FiniteTest (J : Law Z) : Set (Set (Joining.Path Z)) :=
  {s | ∃ hs : MeasurableSet s, ∃ d : ℕ, ∀ Y, Sees J d Y →
    event (J.ξ : Measure (Joining.Path Z)) hs ∈ Y.S}

theorem Sees.mono {Y : PathBase J} {i j} (h : Sees J j Y) (hi : i ≤ j) : Sees J i Y :=
  fun p hp => h p (by omega)

theorem test_basic (J : Law Z) (p : Poly) {s : Set Z.Y} (hs : MeasurableSet s) :
    (fun z => z p) ⁻¹' s ∈ FiniteTest J := by
  refine ⟨(J.coord p).measurable hs,p.natDegree,fun Y h => ?_⟩
  exact (pull_event (J.coord p) hs) ▸ h p (by omega) (event _ hs)

theorem test_pi (J : Law Z) : IsPiSystem (FiniteTest J) := by
  rintro s ⟨hs,d,hd⟩ t ⟨ht,e,he⟩ _
  refine ⟨hs.inter ht,max d e,fun Y h => ?_⟩
  have hh := Y.S.mul_mem (hd Y (h.mono (le_max_left _ _))) (he Y (h.mono (le_max_right _ _)))
  have hi : event (J.ξ : Measure (Joining.Path Z)) (hs.inter ht) =
      event _ hs * event _ ht := by
    apply B.ext
    refine (event_ae _ _).trans (EventuallyEq.trans ?_ (B.mul _ _).symm)
    filter_upwards [event_ae (J.ξ : Measure (Joining.Path Z)) hs,
      event_ae (J.ξ : Measure (Joining.Path Z)) ht] with z hz hw
    rw [hz,hw]
    by_cases a : z ∈ s <;> by_cases b : z ∈ t <;> simp [a,b]
  rwa [hi]

theorem test_generate (J : Law Z) : (inferInstance : MeasurableSpace (Joining.Path Z)) =
    MeasurableSpace.generateFrom (FiniteTest J) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le (by rintro _ ⟨ht,_⟩; exact ht))
  rw [show (inferInstance : MeasurableSpace (Joining.Path Z)) =
      MeasurableSpace.pi (X:=fun _ : Poly => Z.Y) from rfl,
    MeasurableSpace.pi_eq_generateFrom_projections]
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨p,S,hS,rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom (test_basic J p hS)
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
