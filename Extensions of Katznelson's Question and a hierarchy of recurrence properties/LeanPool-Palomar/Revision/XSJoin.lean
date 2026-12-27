module
public import Revision.XSOrtho

/-! Directed joins in the joint compact tower need only generate modulo null sets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight

def Plane.vertical (P : Plane) : Process :=
  ⟨P.X,P.m,P.μ,P.prob,fun n => P.S (b n),P.zero,
    fun i j x => by rw [b_add,P.add],fun _ => P.mp _⟩

def QuotientMap.vertical {P Z : Plane} (q : QuotientMap P Z) :
    Levels.Factor P.vertical Z.vertical := ⟨q.f,q.mp,fun _ => q.eq _⟩

variable {P : Plane} {I : Type} [Nonempty I] {Z : I → Plane} (q : ∀ i, QuotientMap P (Z i))

theorem total_of_generated
    (hd : Directed (· ⊆ ·) (Levels.Events (fun i => (q i).vertical)))
    (hg : Levels.Spans (fun i => (q i).vertical)) : Total q := by
  let p := fun i => (q i).vertical
  have hu : Set.univ ∈ Levels.Early p :=
    ⟨Classical.arbitrary I,MeasurableSet.univ,Set.univ,MeasurableSet.univ,EventuallyEq.rfl⟩
  intro x hx
  have hi : Integrable x P.μ := (Lp.memLp x).integrable (by norm_num)
  have hz : ∀ A ∈ Levels.Early p, ∫ z in A, x z ∂P.μ = 0 := by
    rintro A ⟨i,_,B,hb,e⟩
    exact (setIntegral_congr_set e).trans (orthogonal_event (q i) x (hx i) hb)
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 P.μ).symm
  apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hi.integrableOn)
  intro A ha _
  obtain ⟨B,hb,e⟩ := hg A ha
  exact (setIntegral_congr_set e).trans
    (generated_zero hi (Levels.early_ring p hd) hu (by rintro _ ⟨i,hi,_⟩; exact hi) hz B hb)

theorem Joint.limit_of_generated [Countable I] (h : ∀ i, Joint (Z i))
    (hd : Directed (· ⊆ ·) (Levels.Events (fun i => (q i).vertical)))
    (hg : Levels.Spans (fun i => (q i).vertical)) : Joint P :=
  .limit Z h q (total_of_generated q hd hg)


end Katznelson.Lifting.Averaging
end
