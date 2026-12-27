module
public import Revision.GMixed
public import Revision.GCancel

/-! Closure under arbitrary products by total degree and bilinearity. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


variable {L : Filter ℕ} {f g : R}

theorem multiply (h : Zeros L) (P Q : SpecialGP) : Pair L P Q := by
  suffices ∀ k : ℕ, ∀ a b : SpecialGP, a.degree + b.degree ≤ k → Pair L a b from
    this _ P Q le_rfl
  intro k
  induction k with
  | zero => intro p q hp; have := p.degree_pos; omega
  | succ k ih =>
    intro p q hp
    exact cancel h p q (mixed h _ _ fun a b hh => ih a b (by omega))
      (mixed h _ _ fun a b hh => ih a b (by omega))
      (combine h _ _ fun a b hh => ih a b (by omega))

theorem Span.linear (hf : Span L f)
    (h : ∀ P, Span L (fun n => digit P n * g n)) :
    Span L (fun n => f n * g n) := by
  induction hf with
  | zero => simp only [zero_mul]; exact .zero
  | leaf p => exact h p
  | add _ _ hi hj => simp only [add_mul]; exact hi.add hj
  | scale a _ hi => simp only [mul_assoc]; exact hi.scale a
  | agree _ eq hi => exact hi.agree (eq.mul (EventuallyEq.refl _ _))

theorem Span.mul (hf : Span L f) (hg : Span L g) (h : Zeros L) :
    Span L (fun n => f n * g n) := by
  apply hf.linear
  intro p
  simp only [mul_comm (digit p _)]
  exact hg.linear fun q => multiply h q p

theorem Span.approx (hf : Span L f) (h : Zeros L) : Approx L f := by
  simpa using hf.wrap h 1 0

end Katznelson.Expressions
end
