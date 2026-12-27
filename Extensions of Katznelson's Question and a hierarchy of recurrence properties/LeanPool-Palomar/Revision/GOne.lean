module
public import Revision.GTape
public import Revision.GJoin

/-! Common finite-dimensional realization of a finite list of integer times. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


inductive InReg (A : Register) : Time → Prop where
  | zero : InReg A (fun _ => 0)
  | entry (i j : A.I) (h : i ≠ j) : InReg A (fun t => A.M t i j)
  | add {f g} : InReg A f → InReg A g → InReg A (fun n => f n + g n)
  | agree {f g} : InReg A f → f =ᶠ[around] g → InReg A g

theorem InReg.enlarge {A B : Register} {p : Time} (h : InReg A p) (he : A.Under B) :
    InReg B p := by
  obtain ⟨u,hu,hh⟩ := he
  induction h with
  | zero => exact .zero
  | entry i j h => exact (InReg.entry (u i) (u j) (hu.ne h)).agree (Eventually.of_forall fun t => hh t i j)
  | add _ _ hi hj => exact hi.add hj
  | agree _ eq hi => exact hi.agree eq

theorem Tape.inReg {p : Time} (h : Tape p) : ∃ A : Register, InReg A p := by
  induction h with
  | zero => exact ⟨basic,.zero⟩
  | entry A i j h => exact ⟨A,.entry i j h⟩
  | add _ _ hi hj =>
    obtain ⟨A,hA⟩ := hi
    obtain ⟨B,hB⟩ := hj
    exact ⟨A.merge B,(hA.enlarge (A.left B)).add (hB.enlarge (A.right B))⟩
  | agree _ eq hi =>
    obtain ⟨A,hA⟩ := hi
    exact ⟨A,hA.agree eq⟩

theorem together {S : Set Time} (hs : S.Finite) (h : ∀ p ∈ S, IntegralCentered p) :
    ∃ A : Register, ∀ p ∈ S, InReg A p := by
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨basic,by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨A,ha⟩ := (integral (h a (Set.mem_insert _ _))).inReg
    obtain ⟨B,hb⟩ := ih (fun p hp => h p (.inr hp))
    refine ⟨A.merge B,fun p hp => ?_⟩
    rcases hp with e | h'
    · subst p; exact ha.enlarge (A.left B)
    exact (hb _ h').enlarge (A.right B)

end Katznelson.Expressions
end
