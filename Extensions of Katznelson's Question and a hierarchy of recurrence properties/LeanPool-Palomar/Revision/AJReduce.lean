module
public import Revision.AJModel
public import Revision.ADCollision
public import Revision.AVanish

/-! Normalize a finite product modulo constant differences, keeping the product pointwise, not only its integral. -/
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
variable {Z : Process}

def Apart (p : Poly) (w : Word Z) := ∀ l ∈ w, (p-l.1).natDegree ≠ 0

def Reduced : Word Z → Prop
  | [] => True
  | (p,_)::w => Apart p w ∧ Reduced w

theorem apart_change {p q r : Poly} (h : (p-q).natDegree = 0)
    (k : (p-r).natDegree ≠ 0) : (q-r).natDegree ≠ 0 := by
  intro hh; apply k
  have e : p-r = p-q+(q-r) := by abel
  rw [e]
  exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (le_of_eq h) (le_of_eq hh)))

theorem insert_reduced (p : Poly) (a : Signal Z) (w : Word Z) (h : Reduced w) :
    ∃ v : Word Z, Reduced v ∧ (∀ l ∈ v, l.1 = p ∨ ∃ j ∈ w, l.1 = j.1) ∧
      ∀ t y, Word.raw v t y = Word.raw ((p,a)::w) t y := by
  induction w with
  | nil =>
    exact ⟨[(p,a)],⟨by simp [Apart],trivial⟩,by simp,fun _ _ => rfl⟩
  | cons l w ih =>
    obtain ⟨q,f⟩ := l
    rw [Reduced] at h
    by_cases he : (q-p).natDegree = 0
    · let m := (q-p).coeff 0
      have hq : q = p + C m := by
        have hk : q-p = C m := eq_C_of_natDegree_eq_zero he
        rw [← hk]; abel
      refine ⟨(p,a.pair (f.turn m))::w,⟨fun j hj => apart_change he (h.1 j hj),h.2⟩,?_,?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl|hl
        · exact Or.inl rfl
        exact Or.inr ⟨_,List.mem_cons_of_mem _ hl,rfl⟩
      intro t y
      rw [Word.raw_cons,Word.raw_cons,Word.raw_cons,hq,eval_add,eval_C,add_comm (eval t p),Z.add]
      exact mul_assoc _ _ _
    obtain ⟨v,hv,hs,ht⟩ := ih h.2
    refine ⟨(q,f)::v,⟨?_,hv⟩,?_,?_⟩
    · intro j hj
      rcases hs _ hj with e|⟨k,hk,e⟩
      · rw [e]; exact he
      rw [e]; exact h.1 k hk
    · intro l hl
      rcases List.mem_cons.mp hl with rfl|hl
      · exact Or.inr ⟨_,List.mem_cons_self,rfl⟩
      exact (hs _ hl).imp_right fun ⟨k,hk,e⟩ => ⟨_,List.mem_cons_of_mem _ hk,e⟩
    intro t y
    rw [Word.raw_cons,ht,Word.raw_cons,Word.raw_cons,Word.raw_cons]
    exact mul_left_comm _ _ _

theorem reduce (w : Word Z) :
    ∃ v : Word Z, Reduced v ∧ ∀ t y, Word.raw v t y = Word.raw w t y := by
  induction w with
  | nil => exact ⟨[],trivial,fun _ _ => rfl⟩
  | cons l w ih =>
    obtain ⟨p,f⟩ := l
    obtain ⟨v,hv,ht⟩ := ih
    obtain ⟨u,hu,_,he⟩ := insert_reduced p f v hv
    exact ⟨u,hu,fun t y => by rw [he,Word.raw_cons,Word.raw_cons,ht]⟩
end Joining

end Katznelson.Lifting.Averaging
end
