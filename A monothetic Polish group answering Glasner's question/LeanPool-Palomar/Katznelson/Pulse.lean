module
public import Katznelson.Shifted
public import Katznelson.Layer

/-! The bookkeeping for translation of the array indices. An elementary
move has either one leading axis or no leading axis. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset
variable {n : ℕ}

abbrev Move (n : ℕ) := Option (Fin n)

def lead (a : Move n) (i : Fin n) : ℤ := if a = some i then 1 else 0
def mult (a : Move n) : ℤ := if a = none then 0 else 1
def early (a : Move n) (k : ℕ) (i : Fin n) : ℤ :=
  if i.val < k then lead a i else 0
def current (a : Move n) (k : ℕ) : ℤ :=
  if hk : k < n then lead a ⟨k,hk⟩ else 0
def later (a : Move n) (k : ℕ) : ℤ :=
  match a with
  | none => 0
  | some i => if k < i.val then 1 else 0

theorem lead_bound (a : Move n) (i : Fin n) : |lead a i| ≤ 1 := by
  unfold lead
  split <;> simp

theorem early_bound (a : Move n) (k : ℕ) (i : Fin n) : |early a k i| ≤ 1 := by
  unfold early
  split
  · exact lead_bound _ _
  simp

theorem current_bound (a : Move n) (k : ℕ) : |current a k| ≤ 1 := by
  unfold current
  split
  · exact lead_bound _ _
  simp

theorem split_pulse (a : Move n) (k : ℕ) :
    mult a - current a k - ∑ i, early a k i = later a k := by
  cases a with
  | none =>
    simp [mult,current,early,lead,later]
  | some i =>
    have he : ∑ j, early (some i) k j = if i.val < k then (1:ℤ) else 0 := by
      rw [sum_eq_single i]
      · simp [early,lead]
      · intro j _ hji
        simp [early,lead,Ne.symm hji]
      simp
    rw [he]
    simp only [mult,current,later,lead,Option.some.injEq,Fin.ext_iff]
    split_ifs <;> simp_all <;> omega

def combine (k : ℕ) (c : ℤ) (d : Fin n → ℤ) (i : Fin n) : ℤ :=
  if i.val < k then d i else if i.val = k then c else 0

theorem combine_shift {a : Move n} {k : ℕ} {c c' : ℤ} {d d' : Fin n → ℤ}
    (hc : c' = c + current a k) (hd : ∀ i, d' i = d i + early a k i)
    (i : Fin n) (hi : i.val ≤ k) :
    combine k c' d' i = combine k c d i + lead a i := by
  rcases lt_or_eq_of_le hi with h|h
  · simp [combine,h,hd,early]
  subst k
  simp [combine,hc,current]

end Katznelson.FiniteRotation
end
