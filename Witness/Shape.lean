module
public import Witness.Expression
public import Mathlib.Tactic.DeriveCountable
/-! A countable grammar with no bounds on the numerical parameters. -/
@[expose] public section
noncomputable section
namespace Witness

inductive Shape
  | zero | var
  | add (u v : Shape)
  | mul (u v : Shape)
  | scale (u : Shape)
  | round (u : Shape)
  deriving Countable

def Shape.names : Shape → Phase → Prop
  | .zero, f => f = fun _ => 0
  | .var, f => f = fun t : ℤ => (t : ℝ)
  | .add u v, f => ∃ p q, u.names p ∧ v.names q ∧ f = fun t => p t + q t
  | .mul u v, f => ∃ p q, u.names p ∧ v.names q ∧ f = fun t => p t * q t
  | .scale u, f => ∃ a : ℝ, ∃ p, u.names p ∧ f = fun t => a * p t
  | .round u, f => ∃ p, u.names p ∧ f = fun t => (rnd (p t) : ℝ)

theorem Centered.named {f : Phase} (hf : Centered f) : ∃ a : Shape, a.names f := by
  induction hf with
  | zero => exact ⟨.zero,rfl⟩
  | var => exact ⟨.var,rfl⟩
  | add _ _ ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    exact ⟨.add u v,_,_,hu,hv,rfl⟩
  | mul _ _ ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    exact ⟨.mul u v,_,_,hu,hv,rfl⟩
  | scale a _ ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨.scale u,a,_,hu,rfl⟩
  | round _ ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨.round u,_,hu,rfl⟩

theorem Shape.lift {a : Shape} {f : Vector} (hf : ∀ j, a.names (f j)) :
    LiftCentered f := by
  induction a generalizing f with
  | zero =>
    simp only [Shape.names] at hf
    rw [funext hf]
    exact .zero
  | var =>
    simp only [Shape.names] at hf
    rw [funext hf]
    exact .var
  | add u v ih jh =>
    simp only [Shape.names] at hf
    choose p q hp hq he using hf
    rw [funext he]
    exact .add (ih hp) (jh hq)
  | mul u v ih jh =>
    simp only [Shape.names] at hf
    choose p q hp hq he using hf
    rw [funext he]
    exact .mul (ih hp) (jh hq)
  | scale u ih =>
    simp only [Shape.names] at hf
    choose a p hp he using hf
    rw [funext he]
    exact .scale a (ih hp)
  | round u ih =>
    simp only [Shape.names] at hf
    choose p hp he using hf
    rw [funext he]
    exact .round (ih hp)
end Witness
