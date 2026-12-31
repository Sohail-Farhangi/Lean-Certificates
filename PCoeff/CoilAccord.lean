module

public import PCoeff.CoilBan
public import PCoeff.CoilNoFive
public import PCoeff.CoilShrinkL
public import PCoeff.CoilShrinkR

/-! # The two-block parity constraint -/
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


def Proper (n : ℕ) := n % 2 = 0 ∨ n % 4 = 3

def Accord (n m : ℕ) := Proper n ∧ Proper m ∧ (n % 2 = 0 ∨ m % 2 = 0)

theorem Joined.accord (h : Joined r U V) (hs : Solitary r) (hu : U ≠ []) (hv : V ≠ []) :
    Accord U.length V.length := by
  generalize hm : U.length + V.length = m
  induction m using Nat.strong_induction_on generalizing U V with
  | h m ih =>
    obtain ⟨hx,hy⟩ := h.size hs hu hv
    by_cases ha : 9 ≤ U.length
    · obtain ⟨L,hl,he⟩ := h.shrinkRight (by omega) hy
      have ht := ih (L.length + V.length) (by omega) hl
        (fun ho ↦ by simp [ho] at he; omega) hv rfl
      unfold Accord Proper at ht ⊢
      omega
    by_cases hb : 9 ≤ V.length
    · obtain ⟨L,hl,he⟩ := h.shrinkLeft (by omega) hx
      have ht := ih (U.length + L.length) (by omega) hl hu
        (fun ho ↦ by simp [ho] at he; omega) rfl
      unfold Accord Proper at ht ⊢
      omega

    have hx' : U.length ≠ 5 := fun he ↦ h.five₁ hs he hy
    have hy' : V.length ≠ 5 := h.five₂ hs hx
    have disj (j : ℕ) (hj : 2 ≤ j) (he : j ≠ 5) (hh : ¬ 9 ≤ j) :
        j % 2 = 0 ∨ j = 3 ∨ j = 7 := by omega
    have hq (j : ℕ) (hj : j % 2 = 0 ∨ j = 3 ∨ j = 7) : Proper j := by
      rcases hj with h|rfl|rfl
      · exact .inl h
      · exact .inr rfl
      · exact .inr rfl
    have hu' := disj _ hx hx' ha
    have hv' := disj _ hy hy' hb
    refine ⟨hq _ hu',hq _ hv',?_⟩
    rcases hu' with he|(he|he)
    · exact .inl he
    · rcases hv' with hg|hg|hg
      · exact .inr hg
      · exact (h.ban33 hs he hg).elim
      · exact (h.ban37 hs he hg).elim
    rcases hv' with hg|hg|hg
    · exact .inr hg
    · exact (h.ban73 hs he hg).elim
    · exact (h.ban77 hs he hg).elim

end Coil
end Hinge
end Prism
end PMix.Fixed
