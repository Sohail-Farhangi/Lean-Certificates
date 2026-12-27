module
public import Revision.XDWBounds
public import Revision.PaperDistal

/-! The five claims (19.1)–(19.5) and the witness of C for the same limiting subshift. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Window
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open ZeroCase Sampler NilBohr NilBohr.Alweiss NilBohr.Arithmetic Lifting.Averaging
variable {X : Set Ω} (C : ZeroCase.Record X)

open Lifting Revised Paper Dynamics
open Lifting.Averaging.Positive

def Estimates {X : Set Ω} (C : ZeroCase.Record X) (E : ℕ → Set ℕ) :=
    (∀ x ∈ X, 1 < dist (x 1) (x 0)) ∧
    (∀ j, (E j).Finite ∧ (E j).Nonempty ∧ ∀ d ∈ E j, 0 < d) ∧
    Tendsto (fun j => sInf (E j)) atTop atTop ∧
    Tendsto (fun j => sSup ((fun d : ℕ => deviation C (d-1:ℤ)) '' E j)) atTop (𝓝 0) ∧
    (∀ j : ℕ, ∀ β : Fin j → UnitAddCircle, ∃ d ∈ E j, ‖d • β‖ < (1/2:ℝ)^j) ∧
    (∀ W ∈ arithmeticFilter, ∀ᶠ j in atTop, (E j ∩ W).Nonempty) ∧
    C.S = {t : ℕ | 0 < t ∧ deviation C (t-1:ℤ) < 1/4}

theorem equations : Estimates C (D C) :=
  ⟨C.gap, fun j => ⟨(bound C j).1,(bound C j).2,
    fun _ h => (Nat.zero_le _).trans_lt (C.late (j+1) _ h)⟩,
    first C,uniform C,rotation C,fun _ h => nil C h,exact_set C⟩

theorem same_witness :
    ∃ (X : Set Ω) (C : ZeroCase.Record X) (E : ℕ → Set ℕ)
      (μ : ProbabilityMeasure X) (U : Set X),
      Estimates C E ∧ CompleteC C.S ∧ (∀ F, Works C.S F ↔ JointRoot F) ∧
      Strict (C.T.homeo 1) ∧ Rigid (C.T 1) ∧ C.T.ErgodicLaw μ ∧
      WeakMix (C.T 1) (μ : Measure X) ∧
      Ergodic (Prod.map (C.T 1) (C.T 1)) ((μ : Measure X).prod (μ : Measure X)) ∧
      coverEntropy (C.T 1) Set.univ = 0 ∧ IsOpen U ∧ U.Nonempty ∧
      missed (C.T.homeo 1) C.S U := by
  obtain ⟨X,⟨R⟩⟩ := record_exists
  have : CompactSpace X := isCompact_iff_compactSpace.mp R.closed.isCompact
  have : Nonempty X := R.nonempty.to_subtype
  obtain ⟨μ,hμ⟩ := R.T.ergodic_exists
  obtain ⟨U,ho,hn,hm⟩ := R.misses
  exact ⟨X,R,D R,μ,U,equations R,sameC R,joint_iff R,strict_of_system _ R.minimal R.unique,
    R.rigidity,hμ,R.weak hμ.1,Sections.square R hμ,zero_of_rigid (R.T.cont 1) R.rigidity,ho,hn,hm⟩

end Katznelson.ZeroCase.Window
end
