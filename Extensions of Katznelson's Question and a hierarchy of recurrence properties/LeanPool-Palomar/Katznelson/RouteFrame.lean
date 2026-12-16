module
public import Katznelson.RouteBlock

/-! Local frames. All tolerances, orders and summable trigger bounds are specified before choosing graph sizes. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

def q (t : ℕ) := 2^(t+5)

theorem lower (t : ℕ) : 2 ≤ q t := by
  unfold q
  exact Nat.le_self_pow (by omega) _

instance (t : ℕ) : NeZero (q t) := ⟨by unfold q; positivity⟩

abbrev Slot (t : ℕ) := Fin (t+1)
def slot {i t : ℕ} (h : i ≤ t) : Slot t := ⟨i,Nat.lt_succ_of_le h⟩

def bands (t : ℕ) (i : Slot t) := q i.val
def periods (t : ℕ) (i : Slot t) (_ : Fin (bands t i)) :=
  Palette.modulus (t-i.val+1)
def tolerance (t : ℕ) (i : Slot t) := 1/(q i.val:ℝ)
def δ (t : ℕ) := (Palette.precision q t).choose
def dust (t : ℕ) : ℝ := 1/2^(t+4)

theorem fine (t : ℕ) : 0 < δ t ∧ δ t < 1/4 ∧
    ∀ i ≤ t, ∀ j < q i, δ t < Palette.tolerance i j (t-i) :=
  (Palette.precision q t).choose_spec

structure Frame (t : ℕ) where
  K : ℕ
  U : ℕ
  C : Kit (bands t) (periods t) (tolerance t) K U (δ t)
  rare : ∀ y, Less (dust t) (fun x => C.rare x y)

theorem frame (t k u : ℕ) : ∃ A : Frame t, k ≤ A.K ∧ u ≤ A.U := by
  obtain ⟨w,h,C,_,hc,_⟩ := simultaneous (bands t) (periods t) (tolerance t) (max k 2) u
    (fun i => NeZero.pos (q i.val))
    (fun i => by unfold tolerance q; positivity) (le_max_right _ _) (fine t).1
    (show 0 < dust t by unfold dust; positivity)
  exact ⟨⟨_,_,C,hc⟩,le_max_left _ _,h⟩

abbrev Fleet := ∀ t, Frame t

def Frame.mass {t : ℕ} (A : Frame t) :=
  Nat.card (A.C.X × A.C.MasksAt)

def Frame.budget {t : ℕ} (A : Frame t) :=
  max (q t) A.mass

theorem Frame.high_bound {t : ℕ} (A : Frame t) : Fintype.card A.C.X ≤ A.budget := by
  have h : Nat.card A.C.X ≤ A.mass :=
    Nat.card_le_card_of_injective (fun x => (x,(0:A.C.MasksAt))) (by
      intro _ _ he; exact congrArg Prod.fst he)
  rw [Nat.card_eq_fintype_card] at h
  exact h.trans (le_max_right _ _)

end Katznelson.Routing
end
