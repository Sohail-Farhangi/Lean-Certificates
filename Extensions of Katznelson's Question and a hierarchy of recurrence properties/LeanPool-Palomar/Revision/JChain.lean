module
public import Revision.JBelow

/-! The order of invariant equivalences; an arbitrary meet is their intersection. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {X : Type} [MetricSpace X] {T : System X}

namespace Kin

instance instOrder : PartialOrder (Kin T) where
  le := refines
  le_refl _ _ _ h := h
  le_trans _ _ _ h k x y r := k x y (h x y r)
  le_antisymm A B h k := by
    have he : A.r = B.r := funext fun x => funext fun y =>
      propext ⟨h x y,k x y⟩
    cases A
    cases B
    congr

def all (T : System X) : Kin T where
  r _ _ := True
  eqv := ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
  closed := isClosed_univ
  keep _ _ _ _ := trivial

def meet (c : Set (Kin T)) : Kin T where
  r x y := ∀ B ∈ c, B.r x y
  eqv := ⟨fun x B _ => B.eqv.refl x,fun h B hb => B.eqv.symm (h B hb),
    fun h k B hb => B.eqv.trans (h B hb) (k B hb)⟩
  closed := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun B => isClosed_iInter fun _ => B.closed
  keep i x y hx B hb := B.keep i x y (hx B hb)

theorem small {c : Set (Kin T)} (B : c) : (meet c).refines B.val :=
  fun _ _ h => h _ B.property

theorem beneath {c : Set (Kin T)} (hc : IsChain (· ≥ ·) c) (b : c)
    (s : Finset c) : ∃ a : c, ∀ j ∈ s, a.val ≤ j.val := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨b,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a,ha⟩ := ih
    rcases hc.total i.property a.property with h|h
    · exact ⟨a,by simp only [Finset.mem_insert]; rintro _ (rfl|hk); exact h; exact ha _ hk⟩
    · refine ⟨i,?_⟩
      simp only [Finset.mem_insert]
      rintro j (rfl|hk)
      · exact le_rfl
      exact le_trans h (ha _ hk)

end Kin

end Katznelson.Hull
end
