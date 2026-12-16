module
public import Katznelson.RouteCross

/-! From simultaneous packet motions to the intermediate view: first change high coordinates, then the active masks. Nothing is assumed of the resulting colors. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

variable (P : Plan S) (F : Layout A) (h : Ready A) (D : ℕ → ℕ)
    (n : ℕ) (E : Set Record) (a b : Digits)

theorem compare
    (hc : ∀ v ∈ E, ∃ r : Hop P A, v = r.record h D ∧ r.l < n ∧
      Edge A (tops h a) (tops h b) r.l ∧
      ∃ j e, Bend r (tops h b) (F.masks h n a) (F.masks h n b) j e)
    (hd : ∀ r ∈ E, ∀ s ∈ E, s.bit = r.bit → s.last = r.last)
    (hx : ∀ t < n, (∀ v ∈ E, v.last ≠ t) → tops h b t = tops h a t)
    (hy : ∀ t < n, (∀ v ∈ E, ¬masked (F.cut P n a) v t) →
      F.masks h n b t = F.masks h n a t) :
    ∃ u, Comparison (F.cut P n a) E (F.view P h n a) u (F.view P h n b) := by
  let x := tops h a
  let y := tops h b
  let m := F.masks h n a
  have every (t : ℕ) (ht : t < n) : Edge A x y t ∨ y t = x t := by
    by_cases hv : ∃ v ∈ E, v.last = t
    · obtain ⟨v,hv,rfl⟩ := hv
      obtain ⟨r,rfl,_,he,_⟩ := hc v hv
      exact Or.inl he
    exact .inr (hx t ht (by simpa using hv))
  refine ⟨scene P A a.w y m,?_,?_,?_,hd,?_,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨r,rfl,hr,_⟩ := hc _ hv
    exact hr
  · intro v hv
    obtain ⟨r,rfl,_⟩ := hc _ hv
    exact r.answer
  · intro v hv
    obtain ⟨r,rfl,_⟩ := hc _ hv
    exact congrFun (P.same r.lt.le) (ask r.i)
  · intro c i hi j hj d hd'
    change d < n-i at hd'
    change i < n at hi
    have he := pass P m (every (i+d) (by omega)) c i j (by omega) hj
    rw [Nat.add_sub_cancel_left] at he
    exact he
  · intro v hv ht
    obtain ⟨r,rfl,_,he,_⟩ := hc _ hv
    exact reverse m he ht
  · intro t ht hv
    change (A t).C.P (tops h b t) (m t) = (A t).C.P (tops h a t) (m t) ∧
      (A t).C.bad (tops h b t) (m t) = (A t).C.bad (tops h a t) (m t)
    rw [hx t ht hv]; exact ⟨rfl,rfl⟩
  · intro v hv
    obtain ⟨r,rfl,_,_,j,e,hb⟩ := hc _ hv
    exact ⟨_,_,hb.segment F h D n a a.w b.w⟩
  intro t ht hv
  change (A t).C.P (y t) (F.masks h n b t) = (A t).C.P (y t) (F.masks h n a t) ∧
    (A t).C.bad (y t) (F.masks h n b t) = (A t).C.bad (y t) (F.masks h n a t)
  rw [hy t ht hv]; exact ⟨rfl,rfl⟩

end Katznelson.Routing
end
