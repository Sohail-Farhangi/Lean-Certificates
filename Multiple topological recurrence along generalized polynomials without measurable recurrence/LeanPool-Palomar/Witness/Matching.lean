module
public import Witness.Letters
@[expose] public section
noncomputable section
namespace Witness.Random
open Finset

def matching (S : Finset ℕ) (d : ℕ) (e : Bool) :=
  S.filter fun i => decide (i/d % 2 = 0) = e

theorem different {d : ℕ} (hd : 0 < d) (i : ℕ) :
    decide (i/d % 2 = 0) ≠ decide ((i+d)/d % 2 = 0) := by
  rw [Nat.add_div_right _ hd]
  simp
  omega

theorem centered_match {r d : ℕ} {S : Finset ℕ} (hd : 0 < d)
    (hs : ∀ i ∈ S, i+d < r) (a b e : Bool) :
    Centered (score r d a b) (matching S d e) := by
  intro i hi A ha he h
  obtain ⟨hi',hi''⟩ := mem_filter.mp hi
  apply balanced hd (hs i hi') a b
  intro x u v
  apply congrArg h
  apply sum_congr rfl
  intro k hk
  have hh := (mem_filter.mp (ha hk)).2
  have hn : k ≠ i := fun eq => he (eq ▸ hk)
  have hl : k ≠ i+d := by
    rintro rfl
    exact different hd i (hi''.trans hh.symm)
  have hr : k+d ≠ i := by
    rintro rfl
    exact different hd k (hh.trans hi''.symm)
  unfold score
  rw [change_away hn hl,change_away hr (by omega)]

theorem fourth_bound {r d : ℕ} {S : Finset ℕ} (hd : 0 < d)
    (hs : ∀ i ∈ S, i+d < r) (a b e : Bool) :
    ∑ x, (total (matching S d e) (score r d a b) x)^4 ≤
      4*(r : ℝ)^2 * Fintype.card (Word r) := by
  apply (moment4 (fun _ _ => test_bound _ _ _ _) (centered_match hd hs a b e)).trans
  have h : (matching S d e).card ≤ r := by
    apply le_trans _ (card_range r).le
    apply card_le_card
    intro i hi
    have := hs i (mem_filter.mp hi).1
    exact mem_range.mpr (by omega)
  gcongr
end Witness.Random
