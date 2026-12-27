module
public import Revision.GSpan

/-! Removing the top monomial reduces the total nesting in a mixed product. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


variable {L : Filter ℕ}

def Pair (L : Filter ℕ) (P Q : SpecialGP) :=
  Span L (fun n => digit P n * digit Q n)

theorem mixed (h : Zeros L) (P Q : SpecialGP)
    (ih : ∀ a b : SpecialGP, a.degree + b.degree < P.degree + Q.degree → Pair L a b) :
    Approx L (fun n => P.eval n * digit Q n) := by
  cases P with
  | atom a w _ => exact h.wrap Q a w
  | nest a w hw p =>
    have hs : Span L (fun n => digit p n * digit Q n) :=
      ih p Q (by simp only [SpecialGP.degree]; omega)
    apply (hs.wrap h a w).change
    exact Eventually.of_forall fun n => by simp [digit,SpecialGP.eval,mul_assoc]

theorem combine (h : Zeros L) (P Q : SpecialGP)
    (ih : ∀ a b : SpecialGP, a.degree + b.degree < P.degree + Q.degree → Pair L a b) :
    Approx L (fun n => P.eval n * Q.eval n) := by
  cases P with
  | atom a w hw =>
    cases Q with
    | atom b v hv =>
      let A := SpecialGP.atom (a*b) (w+v) (by omega)
      have hs : Approx L (fun n => A.eval n) := ⟨_,.leaf A,h A⟩
      exact hs.change (Eventually.of_forall fun n => by simp only [A,SpecialGP.eval,pow_add]; ring)
    | nest b v hv q =>
      apply (h.wrap q (a*b) (w+v)).change
      exact Eventually.of_forall fun n => by simp only [digit,SpecialGP.eval,pow_add]; ring
  | nest a w hw p =>
    cases Q with
    | atom b v hv =>
      apply (h.wrap p (a*b) (w+v)).change
      exact Eventually.of_forall fun n => by simp only [digit,SpecialGP.eval,pow_add]; ring
    | nest b v hv q =>
      have hs : Span L (fun n => digit p n * digit q n) :=
        ih p q (by simp only [SpecialGP.degree]; omega)
      apply (hs.wrap h (a*b) (w+v)).change
      exact Eventually.of_forall fun n => by simp only [digit,SpecialGP.eval,pow_add]; ring

end Katznelson.Expressions
end
