module
public import Covers.Indexing

/-! Fabrication parameters are specified before the size recursion. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Switches Routing
open scoped ENNReal

structure Specs where
  M : ℕ → ℕ
  order : ∀ t, 2 ≤ M t
  W : ℕ → ℕ
  δ : ℕ → ℝ
  pos : ∀ t, 0 < δ t

def periodsAt (r : Specs) (t : ℕ) (i : Slot t) (_ : Fin (rangeB t i)) := r.W t

structure UnitAt (r : Specs) (t : ℕ) where
  K : ℕ
  U : ℕ
  C : Wheel (rangeB t) (periodsAt r t) (tolerance t) (r.M t) K U (r.δ t)
  rare : Less (dust t) (fun v : C.X × C.MasksAt => C.bad v.1 v.2 = true)

variable (r : Specs)

theorem make (t k u : ℕ) : ∃ A : UnitAt r t, k ≤ A.K ∧ u ≤ A.U := by
  obtain ⟨_,h,C,_,_,hc⟩ := chooseWheel (rangeB t) (periodsAt r t) (tolerance t) (max k 2) u
    (fun i => by unfold rangeB width q; positivity)
    (fun i => by unfold tolerance q; positivity) (r.order t) (le_max_right _ _) (r.pos t)
    (show 0 < dust t by unfold dust; positivity)
  exact ⟨⟨_,_,C,hc⟩,le_max_left _ _,h⟩

abbrev Factory (r : Specs) := ∀ t, UnitAt r t
variable {r}
def UnitAt.mass {t : ℕ} (A : UnitAt r t) :=
  Nat.card (A.C.X × A.C.MasksAt)

def UnitAt.budget {t : ℕ} (A : UnitAt r t) :=
  max (q t) A.mass

theorem UnitAt.high_bound {t : ℕ} (A : UnitAt r t) : Fintype.card A.C.X ≤ A.budget := by
  have h : Nat.card A.C.X ≤ A.mass :=
    Nat.card_le_card_of_injective (fun x => (x,(0:A.C.MasksAt))) (by
      intro _ _ he; exact congrArg Prod.fst he)
  rw [Nat.card_eq_fintype_card] at h
  exact h.trans (le_max_right _ _)

theorem UnitAt.mask_bound {t : ℕ} (A : UnitAt r t) (j : Slot t) :
    Fintype.card (A.C.Y j) ≤ A.budget := by
  have h := Fintype.card_le_of_injective
    (fun z : A.C.Y j => ((0:A.C.X), (Pi.single j z : A.C.MasksAt))) (by
      intro x y he
      simpa using congrFun (congrArg Prod.snd he) j)
  apply h.trans
  exact (Nat.card_eq_fintype_card (α:=A.C.X × A.C.MasksAt)).symm.le.trans (le_max_right _ _)


end Katznelson.Gears
end
