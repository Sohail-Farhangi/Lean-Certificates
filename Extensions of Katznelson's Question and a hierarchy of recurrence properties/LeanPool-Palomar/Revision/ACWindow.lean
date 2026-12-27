module
public import Revision.ACMatched

/-! Translate by any integer, allowing the translation to be negative. The same weight works on all systems. -/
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

variable {V : Times} {P : Process → Prop} {ι : Type} [Fintype ι] {Z : ι → Process}

def shift (a : ℤ) (α : Weight) : Weight := {α with t := fun i => α.t i + a}

theorem shift_avg (a : ℤ) (α : Weight) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℤ → E) : (shift a α).avg x = α.avg (fun t => x (t+a)) := rfl

def Placement (P : Process → Prop) (V : Times) :=
  ∀ {κ : Type} [Fintype κ] {Y : κ → Process}, (∀ i, P (Y i)) → ∀ w : ∀ i, Word (Y i),
    ∃ L : ∀ i, Space (Y i), (∀ i, Ordinary (w i).x (L i)) ∧
    ∀ (a : ℤ) (r : ℕ) (ε : ℝ), 0 < ε →
      ∃ α : Weight, α.On ((a + ·) '' V r) ∧ ∀ i, dist (α.avg (w i).x) (L i) < ε

theorem placement (hv : Windows V) (hu : Uniform P) (hm : Modelled V P) :
    Placement P V := by
  intro κ _ Y h w
  choose L hL using fun i => hu _ (h i) (w i)
  refine ⟨L,hL,fun a r ε he => ?_⟩
  let w' (i : κ) := Word.move 0 a (w i)
  have hw (i : κ) : (w' i).x = fun t => (w i).x (t+a) :=
    funext fun n => Word.x_translate _ n a
  have ho (i : κ) : Ordinary (w' i).x (L i) := by
    rw [hw]
    exact (hL i).translate a
  obtain ⟨α,ha,ht⟩ := matched hv hu hm h w' ho r ε he
  refine ⟨shift a α,fun i => ⟨_,ha i,add_comm _ _⟩,fun i => ?_⟩
  rw [shift_avg,← hw]
  exact ht i

end Clock

end Katznelson.Lifting.Averaging
end
