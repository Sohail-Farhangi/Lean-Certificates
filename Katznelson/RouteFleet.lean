module
public import Katznelson.RouteFrame
public import Katznelson.RouteAsk

/-! One well-founded recursion, by reverse position. The resulting high thresholds dominate every prefix test and the full local group orders are pairwise coprime. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

def cap (t u : ℕ) := 2 ^ (t^3 * ((u * u^t)^t) * u^t)

def ceiling (t : ℕ) (f : ∀ s, rev s < rev t → Frame s) :=
  max 2 (univ.sup fun j : Fin (rev t) =>
    (f (rev j.val) (by rw [twice]; exact j.isLt)).budget)

theorem earlier_le (t : ℕ) (f : ∀ s, rev s < rev t → Frame s)
    (s : ℕ) (hs : rev s < rev t) : (f s hs).budget ≤ ceiling t f := by
  apply le_trans _ (le_max_right ..)
  have h := le_sup (f:=fun j : Fin (rev t) =>
    (f (rev j.val) (by rw [twice]; exact j.isLt)).budget) (mem_univ (⟨rev s,hs⟩ : Fin (rev t)))
  have he (a b : ℕ) (e : a = b) (ha : rev a < rev t) (hb : rev b < rev t) :
      (f a ha).budget = (f b hb).budget := by subst b; rfl
  exact le_trans (he s _ (twice s).symm hs (by rw [twice]; exact hs)).le h

def assemble (t : ℕ) : Frame t :=
  let u := ceiling t (fun s _ => assemble s)
  (frame t (cap t u) u).choose
termination_by rev t

def Ready (A : Fleet) := ∀ t, ∃ u ≥ 2, (∀ s, rev s < rev t → (A s).budget ≤ u) ∧
    u ≤ (A t).U ∧ cap t u ≤ (A t).K

theorem schedule : Ready assemble := by
  intro t
  let u := ceiling t (fun s _ => assemble s)
  have he : assemble t = (frame t (cap t u) u).choose := by
    conv => lhs; rw [assemble]
  exact ⟨u,le_max_left _ _,earlier_le t _,by rw [he]; exact (frame t (cap t u) u).choose_spec.2,
    by rw [he]; exact (frame t (cap t u) u).choose_spec.1⟩

theorem Ready.disjoint {A : Fleet} (h : Ready A) {s t : ℕ} (hs : s ≠ t) :
    (A s).mass.Coprime (A t).mass := by
  have earlier' {i j : ℕ} (hi : rev i < rev j) : (A j).mass.Coprime (A i).mass := by
    obtain ⟨u,_,hf,hu,_⟩ := h j
    exact (A j).C.fresh _ Nat.card_pos ((le_max_right _ _).trans ((hf i hi).trans hu))
  rcases lt_trichotomy (rev s) (rev t) with h'|h'|h'
  · exact (earlier' h').symm
  · apply False.elim
    apply hs
    simpa only [twice] using congrArg rev h'
  exact earlier' h'

end Katznelson.Routing
end
