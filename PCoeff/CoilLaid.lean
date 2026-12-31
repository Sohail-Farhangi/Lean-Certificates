module

public import PCoeff.CoilPull

/-! # Reversed blocks in a common order -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}


/-- The two words split into blocks in the same order, with the
letters inside each block reversed. Empty blocks are not used. -/
inductive Laid : List (Fin k) → List (Fin k) → Prop
  | nil : Laid [] []
  | add {U X Y : List (Fin k)} : U ≠ [] → Laid X Y → Laid (U++X) (U.reverse++Y)

theorem Laid.perm (h : Laid X Y) : X.Perm Y := by
  induction h with
  | nil => simp
  | @add U _ _ _ _ ih => exact (List.reverse_perm U).symm.append ih

theorem Laid.append (h : Laid A B) (g : Laid X Y) : Laid (A++X) (B++Y) := by
  induction h with
  | nil => exact g
  | add hc _ hh => simpa using Laid.add hc hh

theorem Laid.last (h : Laid A B) (hu : U ≠ []) : Laid (A++U) (B++U.reverse) := by
  simpa using h.append (Laid.add hu (.nil : Laid [] []))

theorem Prefix.finish (h : Prefix r a b n X Y A B) :
    ∃ P Q, Realm r a b (P++X) (Q++Y) ∧ Laid P Q ∧ P.length = n := by
  induction n using Nat.strong_induction_on generalizing X Y A B with
  | h n ih =>
    by_cases hn : n = 0
    · have ha := List.length_eq_zero_iff.mp (h.2.1.trans hn)
      have hb := List.length_eq_zero_iff.mp (h.perm.length_eq.symm.trans (h.2.1.trans hn))
      exact ⟨[],[],by simpa [ha,hb] using h.1,.nil,hn.symm⟩
    obtain ⟨P,Q,U,hU,hP,he,hp,_⟩ := h.pulled (Nat.pos_of_ne_zero hn)
    obtain ⟨V,W,hr,hv,hw⟩ := ih P.length (hP.trans_eq h.2.1) hp

    exact ⟨V++U,W++U.reverse,by simpa using hr,hv.last hU,
      by rw [List.length_append,hw,he,h.2.1]⟩

end Coil
end Hinge
end Prism
end PMix.Fixed
