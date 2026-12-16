module
public import Katznelson.RouteRegister

/-! Fill all nonparticipating mask addresses with zero. The agreeing ranks in the current batch need no entries. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

variable {S : Set Profile} (P : Plan S) (A : Fleet) {n i : ℕ}

abbrev enabled (n i t : ℕ) := t < start n ∧ i ≤ t ∧ P.atRank t (ask i) ≠ P.p n (ask i)

instance (n i t : ℕ) : Decidable (enabled P n i t) := by unfold enabled; infer_instance

theorem enabled_iff {t : ℕ} (hi : i ≤ n) :
    enabled P n i t ↔
    i ≤ t ∧ t < start n+i ∧ P.atRank t (ask i) ≠ P.p n (ask i) := by
  constructor
  · exact fun h => ⟨h.2.1,by have := h.1; omega,h.2.2⟩
  rintro ⟨h₁,h₂,h₃⟩
  refine ⟨?_,h₁,h₃⟩
  by_contra! hf
  have he : P.atRank t = P.p n :=
    (congrArg P.atRank (Nat.add_sub_of_le hf)).symm.trans (P.same (by omega))
  exact h₃ (congrFun he _)

def here {t : ℕ} (h : enabled P n i t) : Active P n i := ⟨⟨t,h.1⟩,h.2⟩

def extend (v : Label P A n i) (t : ℕ) : (A t).C.MasksAt :=
  if h : enabled P n i t then Pi.single (slot h.2.1) (v.2 (here P h)) else 0

def packet (x : (A (start n+i)).C.X) (v : Label P A n i) : Packet A (start n+i) :=
  (x,fun t => extend P A v t.val)

theorem extend_zero {t : ℕ} (h : ¬enabled P n i t) (v : Label P A n i) :
    extend P A v t = 0 := dite_eq_right h

theorem inserted {t : ℕ} (h : enabled P n i t) (v : Label P A n i) :
    extend P A v t (slot h.2.1) = v.2 (here P h) := by
  rw [extend,dite_eq_left h]
  exact Pi.single_eq_same (slot h.2.1) _

theorem other {t : ℕ} {j : Slot t} (h : j.val ≠ i) (v : Label P A n i) :
    extend P A v t j = 0 := by
  rw [extend]
  split
  · exact Pi.single_eq_of_ne (show j ≠ slot ‹enabled P n i t›.2.1 from
      fun e => h (congrArg Fin.val e)) _
  rfl

end Katznelson.Routing
end
