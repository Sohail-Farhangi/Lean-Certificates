module
public import Covers.Specs

/-! Reverse induction in each batch: only the already selected mask dimensions enter the bounds. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Switches Routing
open scoped ENNReal

variable {r : Specs}
def boundAt (t : ℕ) (f : ∀ s, rev s < rev t → UnitAt r s) :=
  max 2 (univ.sup fun j : Fin (rev t) =>
    (f (rev j.val) (by rw [Routing.twice]; exact j.isLt)).budget)

theorem budget_le (t : ℕ) (f : ∀ s, rev s < rev t → UnitAt r s)
    (s : ℕ) (hs : rev s < rev t) : (f s hs).budget ≤ boundAt t f := by
  apply le_trans _ (le_max_right ..)
  have h := le_sup (f:=fun j : Fin (rev t) =>
    (f (rev j.val) (by rw [Routing.twice]; exact j.isLt)).budget) (mem_univ (⟨rev s,hs⟩ : Fin (rev t)))
  have he (a b : ℕ) (e : a = b) (ha : rev a < rev t) (hb : rev b < rev t) :
      (f a ha).budget = (f b hb).budget := by subst b; rfl
  exact le_trans (he s _ (Routing.twice s).symm hs (by rw [Routing.twice]; exact hs)).le h

def supplyAt (r : Specs) (t : ℕ) : UnitAt r t :=
  let u := boundAt t (fun s _ => supplyAt r s)
  (make r t (cap t u) u).choose
termination_by rev t

def Supplied (A : Factory r) := ∀ t, ∃ u ≥ 2, (∀ s, rev s < rev t → (A s).budget ≤ u) ∧
    u ≤ (A t).U ∧ cap t u ≤ (A t).K

variable (r)
theorem supplied : Supplied (supplyAt r) := by
  intro t
  let u := boundAt t (fun s _ => supplyAt r s)
  have he : supplyAt r t = (make r t (cap t u) u).choose := by
    conv => lhs; rw [supplyAt]
  exact ⟨u,le_max_left _ _,budget_le t _,by rw [he]; exact (make r t (cap t u) u).choose_spec.2,
    by rw [he]; exact (make r t (cap t u) u).choose_spec.1⟩


end Katznelson.Gears
end
