module
public import Katznelson.GatePulse

/-! After excluding carries the high steps are taken first, the mask steps second. The fields are local data, not assertions about the finished colors. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

structure Comparison (K : Cut) (E : Set Record) (x u y : View) : Prop where
  reach : ∀ r ∈ E, r.last < K.n
  side : ∀ r ∈ E, K.ρ r.last = r.bit
  answer : ∀ r ∈ E, K.p r.last (K.k r.first) = r.bit
  distinct : ∀ r ∈ E, ∀ s ∈ E, s.bit = r.bit → s.last = r.last
  close : ∀ a i, i < K.n → QuietRow K x u a i
  horizontal : ∀ r ∈ E, (x.bad r.last ≠ true ∨ u.bad r.last ≠ true) →
    dist (u.P r.last) (-x.P r.last) < 1
  rest : ∀ t < K.n, (∀ r ∈ E, r.last ≠ t) → u.P t = x.P t ∧ u.bad t = x.bad t
  mask : ∀ r ∈ E, ∃ b e, Segment K r u y b e
  still : ∀ t < K.n, (∀ r ∈ E, ¬masked K r t) → y.P t = u.P t ∧ y.bad t = u.bad t

namespace Comparison
variable {K : Cut} {E : Set Record} {x u y : View}
variable (D : Comparison K E x u y) (h : aux K y = aux K x)
include D h

theorem moved {r : Record} (hr : r ∈ E) {t : ℕ} (ht : masked K r t) :
    y.P t = u.P t ∧ y.bad t = false ∧ u.bad t = false := by
  obtain ⟨b,e,hs⟩ := D.mask r hr
  exact no_full hs (D.reach r hr) (D.close _) h t ht

theorem vertical {t : ℕ} (ht : t < K.n) : y.P t = u.P t ∧ y.bad t = u.bad t := by
  by_cases hm : ∃ r ∈ E, masked K r t
  · obtain ⟨r,hr,hm⟩ := hm
    obtain ⟨a,b,c⟩ := D.moved h hr hm
    exact ⟨a,b.trans c.symm⟩
  exact D.still _ ht (fun r hr hh => hm ⟨r,hr,hh⟩)

theorem triggered {r : Record} (hr : r ∈ E) :
    x.bad r.last = true ∧ u.bad r.last = true := by
  by_contra neg
  have he := D.horizontal r hr (not_and_or.mp neg)
  apply pulse (D.reach r hr) (cell K x r.bit) (cell K y r.bit) _ _
    (congrArg Prod.snd (congrFun h r.bit))
  · intro t ht hn
    unfold cell
    by_cases ha : K.ρ t = r.bit
    · have hm := D.rest t ht (by
        intro s hs hl
        have eq := D.side s hs
        rw [hl,ha] at eq
        exact hn (hl.symm.trans (D.distinct r hr s hs eq.symm)))
      rw [(D.vertical h ht).1,hm.1]
    rw [ite_eq_right ha,ite_eq_right ha]
  · unfold cell
    rw [ite_eq_left (D.side r hr),ite_eq_left (D.side r hr),← neg_left,spin_right,
      (D.vertical h (D.reach r hr)).1]
    exact he

theorem unchanged {t : ℕ} (ht : t < K.n) : y.bad t = x.bad t := by
  rw [(D.vertical h ht).2]
  by_cases ha : ∃ r ∈ E, r.last = t
  · obtain ⟨r,hr,rfl⟩ := ha
    obtain ⟨a,b⟩ := D.triggered h hr
    exact b.trans a.symm
  exact (D.rest t ht (fun r hr hh => ha ⟨r,hr,hh⟩)).2

end Comparison

end Katznelson.Palette
end
